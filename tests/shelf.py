#!/usr/bin/env python3
"""shelf.py SHELF PORT: programs/Shelf/Main.lean, as a browser uses it. SHELF must have been built with PORT."""
import concurrent.futures, http.client, os, re, subprocess, sys, tempfile, time
APP, PORT = os.path.abspath(sys.argv[1]), int(sys.argv[2]); failed = 0
def check(n, ok, got=""):
    global failed; failed += not ok; print("ok  " if ok else "FAIL", n, "" if ok else repr(got)[:900], flush=True)
def ask(method, path, body=None, **h):
    c = http.client.HTTPConnection("127.0.0.1", PORT, timeout=10); c.request(method, path, body, {k.replace("_", "-"): v for k, v in h.items()}); a = c.getresponse(); a.body = a.read(); c.close(); return a
def put(name, type, data, **h): return ask("POST", "/put", f'--b\r\nContent-Disposition: form-data; name="file"; filename="{name}"\r\nContent-Type: {type}\r\n\r\n'.encode() + data + b"\r\n--b--\r\n", Content_Type="multipart/form-data; boundary=b", **h)
with tempfile.TemporaryDirectory() as d:
    def start():
        p = subprocess.Popen([APP, d + "/files"], cwd=d, stdout=open(d + "/log", "a"))
        for _ in range(200):
            try: ask("GET", "/"); return p
            except OSError: time.sleep(.02)
        return p
    p = start()
    try:
        check("nothing there", b"<ul></ul>" in ask("GET", "/").body)
        a = put("<b>é.html", "text/html", b"<script>1</script>"); b = put("p.png", "image/png", b"\x89PNG"); check("two files", (a.status, a.headers["Location"], b.status) == (303, "/", 303), (a.status, a.body))
        page = ask("GET", "/").body.decode(); ids = re.findall(r"/get/([0-9a-f]{32})", page); check("both are on the page, the newest first", len(ids) == 2 and page.index("p.png") < page.index("&lt;b&gt;é.html") and "<b>é" not in page, page)
        check("they are in the directory", sorted(ids) == sorted(os.listdir(d + "/files")))
        a = ask("GET", "/see/" + ids[0]); check("a picture is shown", a.body == b"\x89PNG" and a.headers["Content-Disposition"].startswith("inline"), a.headers.items()); a = ask("GET", "/see/" + ids[1]); check("a page is not", a.body == b"<script>1</script>" and a.headers["Content-Disposition"].startswith("attachment"), a.headers.items())
        check("saved", ask("GET", "/get/" + ids[0]).headers["Content-Disposition"].startswith("attachment")); check("nothing else", [ask("GET", x).status for x in ("/get/.shelf", "/get/..%2f.shelf", "/get/" + "0" * 32, "/x", "/put")] == [404] * 5)
        a = put("x", "x/y", b"1", Sec_Fetch_Site="cross-site"); check("not from another site", a.status == 403 and len(os.listdir(d + "/files")) == 2, a.status); check("nor to throw away", ask("POST", "/drop/" + ids[0], "", Origin="https://evil.test").status == 403)
        p.kill(); p.wait(); p = start(); check("still there after a new start", ask("GET", "/get/" + ids[1]).body == b"<script>1</script>")
        a = ask("POST", "/drop/" + ids[1], ""); check("thrown away", a.status == 303 and os.listdir(d + "/files") == [ids[0]] and ask("GET", "/get/" + ids[1]).status == 404, a.status); check("only once", ask("POST", "/drop/" + ids[1], "").status == 404)
        os.remove(f"{d}/files/{ids[0]}"); check("one that is gone", ask("GET", "/get/" + ids[0]).status == 404)
        # Another thread writes the lines, so the last one can come after the answer.
        want = re.compile(r' info  httpLog\.answered answered client="127\.0\.0\.1:\d+" method="GET" path="/get/' + ids[0] + r'" status=404 bytes=\d+ whole=true milliseconds=\d+\n'); end = time.time() + 5
        while not want.search(l := open(d + "/log").read()) and time.time() < end: time.sleep(.02)
        check("without a word in the program, the log has who, what and how it went", want.search(l) and ' method="POST" ' in l and "p.png" not in l, l[-900:])
        # Many at once, and killed right after the last answer: the list in the file is the newest, and not one that was written late.
        # One from before is in the list, and its file is gone.
        old = len(re.findall("/get/", ask("GET", "/").body.decode()))
        for turn in range(12):
            with concurrent.futures.ThreadPoolExecutor(12) as pool: got = list(pool.map(lambda i: put(f"{turn}-{i}", "x/y", b"1").status, range(40)))
            p.kill(); p.wait(); p = start(); page = ask("GET", "/").body.decode(); names = {n for n in re.findall(r"\d+-\d+(?=<)", page)}
            there = len(re.findall("/get/", page)); files = len(os.listdir(d + "/files"))
            if not (set(got) == {303} and there - old == files == 40 * (turn + 1) and all(f"{turn}-{i}" in names for i in range(40))): break
        else: turn = "all"
        check("put at the same time", turn == "all", (turn, set(got), there, files))
    finally: p.kill(); p.wait()
print("pass" if not failed else f"{failed} failed"); sys.exit(failed > 0)

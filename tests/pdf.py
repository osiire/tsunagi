#!/usr/bin/env python3
"""Tests `pdf/`, and `invoice` if its program is named: PDFs are made with a font that is made here, and read again here. If poppler (`pdftotext`) and Ghostscript are there, they read them too."""
import json, random, re, shutil, struct, subprocess, sys, tempfile, zlib, build
failed = 0; rnd = random.Random(7)
def check(n, ok, got=""):
    global failed; failed += not ok; print("ok  " if ok else "FAIL", n, "" if ok else str(got)[:1500])

# ---- A font: ASCII is 500 wide and all else 1000. The outline of each glyph is a box of its own size, so one can be told from another.
WIDE = "日本語請求書株式会社御中品名数量金額、。（）「」ーぁっアイウ￥　𠮷葛"
CHARS = [chr(c) for c in range(32, 127)] + list("é") + list(WIDE)
# What the example shows, so that it can be made with this font.
EXAMPLE = open(build.ROOT + "/programs/Invoice/Main.lean").read(); CHARS += sorted({c for c in EXAMPLE if ord(c) > 126} - set(CHARS))
SHARED = {"Α": "A"}  # Greek and Latin with one glyph
def box(n): return struct.pack(">hhhhh", 1, 0, 0, 100 + n, 700) + struct.pack(">HH", 3, 0) + bytes([1] * 4) + struct.pack(">hhhh", 0, 100 + n, 0, -100 - n) + struct.pack(">hhhh", 0, 0, 700, 0)
def font(cmap12=True, change=None, fstype=0):
    gid = {c: i + 1 for i, c in enumerate(CHARS)}; gid.update({k: gid[v] for k, v in SHARED.items()})
    # A part that no character has, behind all others. `é` is made of `e` and of it.
    accent = len(CHARS) + 1; n = accent + 1
    glyphs = [box(0)] + [b"" if c in " 　" else box(gid[c]) for c in CHARS] + [box(accent)]
    glyphs[gid["é"]] = struct.pack(">hhhhh", -1, 0, 0, 500, 900) + struct.pack(">HHbb", 0x0020 | 2, gid["e"], 0, 0) + struct.pack(">HHhh", 1 | 2, accent, 10, 20)
    glyf, loca = b"", [0]
    for g in glyphs: glyf += g + bytes(-len(g) % 4); loca.append(len(glyf))
    wide = [1000] + [500 if ord(c) < 256 else 1000 for c in CHARS]
    low = sorted((ord(c), g) for c, g in gid.items() if ord(c) < 65536); k = len(low) + 1
    four = struct.pack(">HHHHHHH", 4, 16 + 8 * k, 0, 2 * k, 0, 0, 0) + b"".join(struct.pack(">H", c) for c, _ in low) + b"\xff\xff\0\0" + b"".join(struct.pack(">H", c) for c, _ in low) + b"\xff\xff" + b"".join(struct.pack(">H", (g - c) % 65536) for c, g in low) + b"\0\1" + bytes(2 * k)
    every = sorted((ord(c), g) for c, g in gid.items())
    twelve = struct.pack(">HHIII", 12, 0, 16 + 12 * len(every), 0, len(every)) + b"".join(struct.pack(">III", c, c, g) for c, g in every)
    cmap = struct.pack(">HHHHIHHI", 0, 2, 3, 1, 20, 3, 10, 20 + len(four)) + four + twelve if cmap12 else struct.pack(">HHHHI", 0, 1, 3, 1, 12) + four
    name = "Test-Font".encode("utf-16-be")
    tables = {"OS/2": struct.pack(">HhHHH", 4, 500, 400, 5, fstype) + bytes(86), "cmap": cmap, "glyf": glyf,
        "head": struct.pack(">IIIIHH", 0x10000, 0, 0, 0x5F0F3CF5, 0, 1000) + bytes(16) + struct.pack(">hhhhHHhhh", 0, 0, 1000, 900, 0, 8, 2, 1, 0),
        "hhea": struct.pack(">Ihhh", 0x10000, 880, -120, 0) + bytes(24) + struct.pack(">H", n - 1),
        # The last one has no width of its own.
        "hmtx": b"".join(struct.pack(">Hh", w, 0) for w in wide) + struct.pack(">h", 5),
        "loca": b"".join(struct.pack(">I", x) for x in loca), "maxp": struct.pack(">IH", 0x10000, n) + bytes(26),
        "name": struct.pack(">HHHHHHHHH", 0, 1, 18, 3, 1, 0x409, 6, len(name), 0) + name, "post": struct.pack(">Ii", 0x30000, 0) + bytes(24)}
    if change: change(tables)
    rows, data = b"", b""; at = 12 + 16 * len(tables)
    for t, b in sorted(tables.items()): rows += t.encode() + struct.pack(">III", 0, at + len(data), len(b)); data += b + bytes(-len(b) % 4)
    return struct.pack(">IHHHH", 0x10000, len(tables), 0, 0, 0) + rows + data, gid

# ---- Reading a PDF, as strictly as it is written.
class Pdf:
    def __init__(self, b):
        assert b.startswith(b"%PDF-1.7\n") and b.endswith(b"%%EOF\n")
        at = int(re.search(rb"startxref\n(\d+)\n%%EOF\n$", b)[1]); self.o = {}
        head = re.match(rb"xref\n0 (\d+)\n0000000000 65535 f \n", b[at:]); n = int(head[1]); rows = at + head.end()
        for i in range(1, n):
            row = b[rows + 20 * (i - 1):rows + 20 * i]; assert re.fullmatch(rb"\d{10} 00000 n \n", row), row
            p = int(row[:10]); begin = f"{i} 0 obj\n".encode(); assert b[p:p + len(begin)] == begin, i
            p += len(begin); m = re.match(rb"<< /Length (\d+) (.*) >>\nstream\n", b[p:])
            if m:
                s = b[p + m.end():p + m.end() + int(m[1])]; assert b[p + m.end() + int(m[1]):].startswith(b"\nendstream\nendobj\n")
                self.o[i] = (m[2].decode(), zlib.decompress(s) if b"FlateDecode" in m[2] else s)
            else: self.o[i] = (b[p:b.index(b"\nendobj\n", p)].decode(), None)
        assert b[rows + 20 * (n - 1):].startswith(f"trailer\n<< /Size {n} /Root 1 0 R /Info 3 0 R >>".encode())
        self.pages = [int(x) for x in re.findall(r"(\d+) 0 R", re.search(r"/Kids \[(.*?)\]", self.o[2][0])[1])]
        self.fonts = {k: int(v) for k, v in re.findall(r"/(F\d+) (\d+) 0 R", self.o[2][0])}; self.of = {k: self.font(v) for k, v in self.fonts.items()}
    def ref(self, text, key): return int(re.search(rf"/{key} \[?(\d+) 0 R", text)[1])
    def font(self, i):
        top = self.o[i][0]; cid = self.o[self.ref(top, "DescendantFonts")][0]; file = self.o[self.ref(self.o[self.ref(cid, "FontDescriptor")][0], "FontFile2")]
        chars = {int(a, 16): bytes.fromhex(b).decode("utf-16-be") for a, b in re.findall(r"<(\w+)> <(\w+)>\n", self.o[self.ref(top, "ToUnicode")][1].decode().split("endcodespacerange")[1])}
        return {"chars": chars, "widths": [int(x) for x in re.search(r"/W \[0 \[(.*?)\]\]", cid)[1].split()], "file": file[1], "length": int(re.search(r"/Length1 (\d+)", file[0])[1])}
    def texts(self, page):
        """For each text: where it begins from the left and from the top, how wide it is, its size, and what it says."""
        top = self.o[page][0]; height = float(re.search(r"MediaBox \[0 0 \S+ (\S+)\]", top)[1]); out = []
        for f, size, x, y, codes in re.findall(r"/(F\d+) (\S+) Tf (\S+) (\S+) Td <(\w*)> Tj", self.o[self.ref(top, "Contents")][1].decode()):
            f = self.of[f]; l = [int(codes[i:i + 4], 16) for i in range(0, len(codes), 4)]
            out.append((float(x), height - float(y), sum(f["widths"][c] for c in l) * float(size) / 1000, float(size), "".join(f["chars"][c] for c in l)))
        return out
def tables(b, sums=True):
    n = struct.unpack(">H", b[4:6])[0]; out = {}
    for i in range(n):
        t, total, at, size = struct.unpack(">4sIII", b[12 + 16 * i:28 + 16 * i]); d = b[at:at + size]; assert at % 4 == 0 and len(d) == size; out[t.decode()] = d
        if sums and t != b"head": assert sum(struct.unpack(f">{(size + 3) // 4}I", d + bytes(-size % 4))) % 2 ** 32 == total, t
    assert not sums or sum(struct.unpack(f">{len(b) // 4}I", b)) % 2 ** 32 == 0xB1B0AFBA
    return out
def outlines(t):
    n = struct.unpack(">H", t["maxp"][4:6])[0]; l = struct.unpack(f">{n + 1}I", t["loca"]); return [t["glyf"][l[i]:l[i + 1]] for i in range(n)]

PROGRAM = r"""
def styleOf (n : Nat) : pdf.Style := { font := n, size := 12, color := ⟨255, 0, 128⟩ }
def orSay (r : Except String ByteArray) (to : String) : IO Unit := match r with | .ok b => IO.FS.writeBinFile to b | .error e => IO.println e
def fontAt (path : String) : IO pdf.Font := do match pdf.Font.read (← IO.FS.readBinFile path) with | .ok f => pure f | .error e => throw (IO.userError e)
def table (l : List (List String)) : pdf.Table := { columns := [{ title := "No.", width := 40, align := .right }, { title := "品名", width := 100 }, { title := "金額", width := 60, align := .right }], rows := l }
def rowsOf (s : String) : List (List String) := ((json.read s).bind (·.asList)).getD [] |>.map fun r => (r.asList.getD []).filterMap (·.asText)
partial def wrap (f : pdf.Font) (input : IO.FS.Stream) : IO Unit := do
  let line ← input.getLine
  if line.isEmpty then return
  match json.read line with
  | some j => IO.println (json.Value.list ((pdf.wrapped f 10 (((j.field "w").bind (·.asDecimal)).getD 0) (((j.field "t").bind (·.asText)).getD "")).map .text)).line
  | none => IO.println "?"
  wrap f input
def main (a : List String) : IO Unit := do match a with
  | ["wrap", f] => wrap (← fontAt f) (← IO.getStdin)
  | ["doc", f, g, picture, to] =>
    let fonts := #[← fontAt f, ← fontAt g, ← fontAt f]
    let .ok image := pdf.Image.jpeg (← IO.FS.readBinFile picture) | IO.println "no picture"
    orSay ({ fonts, images := #[image], title := "請求書 (1)", author := "é", pages := [
      { marks := [.text 50 60 (styleOf 0) "日本AΑé𠮷 葛", .text 50.5 100.25 (styleOf 1) "Abc", .image 10 20 30 40 0, .line 1 2 3 4 { width := 0.25 }, .box 10 20 30 40 (some .white) (some {})] },
      { width := 300, height := 200, marks := [.text 0 200 (styleOf 0) "日", .image 0 0 300 200 0] }] } : pdf.Document).file to
  | ["flow", f, to] =>
    let fonts := #[← fontAt f]
    let rows := rowsOf (← (← IO.getStdin).getLine)
    orSay (do
      let pages ← pdf.flow fonts { width := 300, height := 200, left := 50, right := 50, top := 30, bottom := 30 } [.text "御中", .table { table rows with foot := [["", "sum", "9"]] }, .text "end"]
        fun page pages => (·.1) <$> pdf.paragraph fonts {} .center 0 175 300 s!"{page}/{pages}"
      ({ fonts, pages } : pdf.Document).file) to
  | ["read", f] => match pdf.Font.read (← IO.FS.readBinFile f) with
    | .error e => IO.println e
    | .ok f => match ({ fonts := #[f], pages := [{ marks := [.text 0 0 {} "Aé日"] }] } : pdf.Document).file with | .ok _ => IO.println "ok" | .error e => IO.println e
  | ["jpeg", f] => match pdf.Image.jpeg (← IO.FS.readBinFile f) with | .ok i => IO.println s!"{i.width} {i.height} {i.colors} {i.adobe}" | .error e => IO.println e
  | ["wrong", f] =>
    let fonts := #[← fontAt f]
    let page (l : List pdf.Mark) := (({ fonts, pages := [{ marks := l }] } : pdf.Document).file).map fun _ => ()
    let flow (l : List pdf.Block) := (pdf.flow fonts { width := 300, height := 200, left := 50, right := 50, top := 30, bottom := 30 } l).map fun _ => ()
    for r in [page [.text 0 0 {} "犬A猫\n"], page [.text 0 0 { font := 1 } "A"], page [.image 0 0 1 1 0], (({ fonts, pages := [] } : pdf.Document).file).map fun _ => (),
        flow [.table (table [["1", "a"]])], flow [.table (table [["1", "a", "1,000,000,000,000"]])], flow [.text "日" { size := 300 }], flow [.marks 141 []], flow [.text "A" { size := 0 }],
        flow [.table { table [] with columns := [{ title := "A", width := 201 }] }], flow [.table { table [["1", "a", "2"]] with style := { size := 90 } }]] do
      IO.println (match r with | .ok _ => "fine" | .error e => e)
  | _ => IO.println "?"
"""
HEAD = "module\npublic import Tsunagi public import Tsunagi.Data public import TsunagiPdf\npublic section\nopen Tsunagi\n"
with tempfile.TemporaryDirectory() as d:
    ok, said = build.build(d, "pdf", PROGRAM, HEAD); check("builds", ok, said)
    if not ok: sys.exit(1)
    def run(*a, input=None):
        r = subprocess.run([d + "/pdf", *a], input=input, capture_output=True, text=True, timeout=60)
        return r.stdout if r.returncode == 0 and not r.stderr else f"status {r.returncode}: {r.stderr}{r.stdout}"
    def put(name, b): open(f"{d}/{name}", "wb").write(b); return f"{d}/{name}"
    def others(name, words):
        """What other readers say of it."""
        if shutil.which("pdftotext"):
            r = subprocess.run(["pdftotext", "-raw", f"{d}/{name}", "-"], capture_output=True, text=True); t = re.sub(r"\s", "", r.stdout)
            check(f"{name}: poppler finds the texts", not r.stderr and all(w in t for w in words), r.stderr + r.stdout)
        else: print("skipped: there is no pdftotext")
        if shutil.which("gs"):
            r = subprocess.run(["gs", "-q", "-dNOPAUSE", "-dBATCH", "-dPDFSTOPONERROR", "-sDEVICE=nullpage", f"{d}/{name}"], capture_output=True, text=True); check(f"{name}: Ghostscript draws it", r.returncode == 0 and not r.stdout + r.stderr, r.stdout + r.stderr)
        else: print("skipped: there is no gs")
    whole, gid = font(); f = put("a.ttf", whole); g = put("b.ttf", font(cmap12=False)[0])
    def picture(w, h, colors, adobe=False, kind=0xC0, bits=8): return b"\xff\xd8\xff\xe0\0\4ab" + (b"\xff\xee\0\x0eAdobe" + bytes(7) if adobe else b"") + b"\xff\xff" + bytes([kind]) + struct.pack(">HBHHB", 8 + 3 * colors, bits, h, w, colors) + bytes(3 * colors) + b"\xff\xd9"

    # ---- A document
    shown = picture(640, 480, 3); said = run("doc", f, g, put("p.jpg", shown), d + "/doc.pdf"); check("a document is made", said == "", said)
    b = open(d + "/doc.pdf", "rb").read(); p = Pdf(b); run("doc", f, g, d + "/p.jpg", d + "/again.pdf"); check("twice the same bytes", b == open(d + "/again.pdf", "rb").read())
    t = p.texts(p.pages[0]); check("texts and places", [(x, round(y, 3), s, w) for x, y, _, s, w in t] == [(50, 60, 12, "日本AΑé𠮷 葛"), (50.5, 100.25, 12, "Abc")], t)
    check("a page of another size", p.texts(p.pages[1])[0][:2] == (0, 200) and "[0 0 300 200]" in p.o[p.pages[1]][0], p.texts(p.pages[1]))
    check("a font that shows nothing is left out", list(p.fonts) == ["F0", "F1"], p.fonts)
    old = outlines(tables(whole, sums=False)); F = p.of["F0"]; t = tables(F["file"]); new = outlines(t)
    check("the length of the font", F["length"] == len(F["file"]))
    check("each character has its glyph and its width", all((c == "é" or new[i] == old[gid[c]]) and F["widths"][i] == (500 if ord(c) < 256 else 1000 if c != "Α" else 500) for i, c in F["chars"].items()) and new[0] == old[0], F["chars"])
    e = new[[i for i, c in F["chars"].items() if c == "é"][0]]; first, second = struct.unpack(">H", e[12:14])[0], struct.unpack(">H", e[18:20])[0]
    check("a glyph of two others brings them along", (new[first], new[second]) == (old[gid["e"]], old[-1]) and second < len(new), (first, second))
    wide = struct.unpack(f">{2 * len(new)}H", t["hmtx"]); check("widths in the font", [wide[2 * i] for i in range(len(F["widths"]))] == F["widths"] and struct.unpack(">H", t["hhea"][34:36])[0] == len(new) and wide[2 * second:2 * second + 2] == (1000, 5), wide)
    images = [o for o in p.o.values() if "/Image" in o[0]]; check("a picture is there once, as it was", len(images) == 1 and images[0][1] == shown and "/Width 640 /Height 480 /ColorSpace /DeviceRGB" in images[0][0], images)
    content = p.o[p.pages[0] + 1][1].decode()
    check("lines, boxes, colours", all(x in content for x in ["1 0 0.502 rg", "0 0 0 RG 0.25 w 1 839.89 m 3 837.89 l S", "1 1 1 rg 10 781.89 30 40 re f", "0.5 w 10 781.89 30 40 re S", "q 30 0 0 40 10 781.89 cm /I0 Do Q"]), content)
    check("title", "/Title <feff" + "請求書 (1)".encode("utf-16-be").hex() + ">" in p.o[3][0], p.o[3])
    if shutil.which("pdftotext"):
        r = subprocess.run(["pdftotext", "-raw", d + "/doc.pdf", "-"], capture_output=True, text=True); check("poppler copies just what was put in", r.stdout.startswith("日本AΑé𠮷 葛\nAbc\f") and "font" not in r.stderr.lower(), r.stdout + r.stderr)

    # ---- Pictures
    for name, b, want in [("gray", picture(3, 5, 1), "3 5 1 false\n"), ("for printing", picture(70, 500, 4, True, 0xC2), "70 500 4 true\n"), ("lossless", picture(3, 5, 3, kind=0xC3), "This kind of JPEG cannot be shown in a PDF.\n"),
            ("12 bits", picture(3, 5, 3, bits=12), "Only a JPEG with 8 bits for each colour can be shown.\n"), ("cut", picture(3, 5, 3)[:14], "This JPEG does not say how large it is.\n"), ("no height", picture(3, 0, 3), "This JPEG does not say how large it is.\n"), ("PNG", b"\x89PNG", "This is not a JPEG.\n"), ("empty", b"", "This is not a JPEG.\n")]:
        said = run("jpeg", put("x.jpg", b)); check("JPEG, " + name, said == want, said)

    # ---- Lines
    notFirst, notLast = "、。）」ーぁっ,.)", "（「("
    cases = [{"w": rnd.choice([5, 10, 23, 40, 77.5]), "t": "".join(rnd.choice("日本語、。（）「」ーっ 　abcde,.()" if rnd.random() < .97 else "\n") for _ in range(rnd.randrange(60)))} for _ in range(3000)]
    lines = [json.loads(l) for l in run("wrap", f, input="".join(json.dumps(c, ensure_ascii=False) + "\n" for c in cases)).splitlines()]
    def width(s): return sum(5 if ord(c) < 256 else 10 for c in s)
    def bad(c, l):
        squeezed = lambda s: re.sub("[ 　\n]", "", s)
        if squeezed("".join(l)) != squeezed(c["t"]): return "something is lost"
        if any(width(x) > c["w"] and len(x) > 1 for x in l): return "too wide"
        if any(x and x[-1] in " 　" for x in l): return "a space at the end"
        if c["t"].count("\n") + 1 > len(l): return "a line of its own is lost"
        # Only what is too wide for one line is cut where it should not be: so what stays together around such a cut is wider than a line.
        t = c["t"]; at = 0
        for x, y in zip(l, l[1:]):
            at = t.index(x, at) + len(x)
            if not x or not y or re.match("[ 　]*\n", t[at:]) or t[at:at + 1] != y[0] or not stays(t[at - 1], t[at]): continue
            a = b = at
            while a > 0 and t[a - 1] != "\n" and stays(t[a - 1], t[a]): a -= 1
            while b < len(t) and t[b] != "\n" and stays(t[b - 1], t[b]): b += 1
            if width(t[a:b].rstrip(" 　")) <= c["w"]: return f"cut in {t[a:b]!r}"
    def stays(a, b): return b in " 　" or a not in " 　" and (b in notFirst or a in notLast or (ord(a) < 256 and ord(b) < 256))
    wrong = [(c, l, bad(c, l)) for c, l in zip(cases, lines) if bad(c, l)]; check(f"{len(lines)} random texts in lines", len(lines) == len(cases) and not wrong, wrong[:2])
    for w, t, want in [(30, "日本語。", ["日本", "語。"]), (30, "日本（語", ["日本", "（語"]), (39, "ab cdefg", ["ab", "cdefg"]), (20, "abcdefg h", ["abcd", "efg", "h"]), (30, "日本語   日", ["日本語", "日"]), (100, "a\r\n\nb\tc", ["a", "", "b c"]), (100, "", [""]), (30, "　日本語", ["　日本", "語"]), (34, "日abc本", ["日abc", "本"]), (5, "日", ["日"]), (25, "￥日", ["￥日"])]:
        got = run("wrap", f, input=json.dumps({"w": w, "t": t}) + "\n"); check(f"lines of {t!r}", json.loads(got) == want, got)

    # ---- Pages
    def flow(rows, name="flow.pdf"):
        said = run("flow", f, f"{d}/{name}", input=json.dumps(rows, ensure_ascii=False) + "\n"); check(f"{name} is made", said == "", said); return Pdf(open(f"{d}/{name}", "rb").read())
    for name, rows in [("none.pdf", []), ("many.pdf", [[str(i), "日本" * (i % 9), f"{i},000"] for i in range(60)]), ("long.pdf", [["1", "語" * 200, "5"], ["2", "a", "6"]])]:
        p = flow(rows, name); pages = [p.texts(x) for x in p.pages]; n = len(pages)
        check(f"{name}: the number of each page", all(x[-1][4] == f"{i + 1}/{n}" and abs(x[-1][0] + x[-1][2] / 2 - 150) < .01 for i, x in enumerate(pages)), n)
        body = [x[:-1] for x in pages]; titles = [i for i, x in enumerate(body) if [y[4] for y in x if y[4] in ("No.", "品名", "金額")] == ["No.", "品名", "金額"]]
        check(f"{name}: titles on each page that has rows", titles == [i for i, x in enumerate(body) if any(y[4] != "end" for y in x)], titles)
        check(f"{name}: all within the borders", all(49.99 <= x and x + w <= 250.01 and 30 <= y - .88 * s and y + .12 * s <= 170.01 for page in body for x, y, w, s, _ in page), body)
        got = "".join(t for page in body for *_, t in page if t not in ("No.", "品名", "金額")); want = "御中" + "".join("".join(r) for r in rows) + "sum9end"
        check(f"{name}: nothing is lost", sorted(got) == sorted(want), (got, want))
        check(f"{name}: on the right", all(abs(x + w - 247) < .01 for page in body for x, _, w, _, t in page if re.fullmatch(r"\d+,000", t)), body)
        def meet(a, b): return a[0] + a[2] > b[0] + .01 and b[0] + b[2] > a[0] + .01 and abs(a[1] - b[1]) < min(a[3], b[3]) - .01
        check(f"{name}: nothing on top of another", not [1 for page in body for i, a in enumerate(page) for b in page[:i] if meet(a, b)], body)
        others(name, ["御中", "sum", "end"])
    check("a row goes on on the next page only if it must", all(sum(t == str(i) for x in map(p.texts, p.pages) for *_, t in x) <= 1 for i in (1, 2)) and len(p.pages) > 2)

    # ---- The example
    if len(sys.argv) > 1:
        r = subprocess.run([sys.argv[1], f, d + "/invoice.pdf"], capture_output=True, text=True); check("the invoice is made", r.returncode == 0 and not r.stderr, r.stdout + r.stderr)
        p = Pdf(open(d + "/invoice.pdf", "rb").read()); l = [t for x in p.pages for *_, t in p.texts(x)]; number = lambda t: int(t.replace(",", "").lstrip("¥"))
        # Behind the unit are the price and the sum of a row.
        rows = [(number(l[i - 1]), number(l[i + 1]), number(l[i + 2])) for i, t in enumerate(l) if t in ("式", "か月", "台")]; total = sum(x[2] for x in rows)
        check("60 rows that are right", len(rows) == 60 and all(a * b == c for a, b, c in rows), rows)
        check("its sums are right", [number(l[l.index(w) + 1]) for w in ("小計", "消費税（10%）", "合計")] == [total, total // 10, total + total // 10] and any(t.endswith(f"¥{total + total // 10:,}") for t in l), l[-12:])
        others("invoice.pdf", ["請求書", "合計", "御中"])

    # ---- What must be refused
    said = run("wrong", f).splitlines(); want = ["does not have '\\n' (U+000a), '犬' (U+72ac), '猫' (U+732b).", "There is no font 1", "There is no image 0", "needs a page", "Row 1 of the table has 2 texts, and there are 3 columns", "the column '金額' is too narrow for '1,000,000,000,000'", "too little room for '日'", "141 points high, and there are 140", "must be more than 0", "201 points wide, and there are 200", "too narrow"]
    check("mistakes are said", len(said) == len(want) and all(w in s for s, w in zip(said, want)), said)
    def broken(name, b, want): said = run("read", put("x.ttf", b)); check("font, " + name, want in said and "status" not in said, said)
    broken("whole", whole, "ok"); broken("CFF", b"OTTO" + whole[4:], "of the kind CFF"); broken("not a font", b"%PDF", "not a TrueType font"); broken("empty", b"", "not a TrueType font")
    broken("not to be embedded", font(fstype=2)[0], "does not allow to put it"); broken("not in part", font(fstype=0x100)[0], "only a part"); broken("cut", whole[:len(whole) // 2], "goes past its end")
    broken("no glyphs", font(change=lambda t: t.pop("glyf"))[0], "no table 'glyf'"); broken("a short head", font(change=lambda t: t.update(head=t["head"][:20]))[0], "'head' of the font is too short")
    def itself(t):  # `é` is made of itself
        l = struct.unpack(f">{len(t['loca']) // 4}I", t["loca"])[gid["é"]]; t["glyf"] = t["glyf"][:l + 12] + struct.pack(">H", gid["é"]) + t["glyf"][l + 14:]
    broken("a glyph of itself", font(change=itself)[0], "ok")
    collection = b"ttcf" + struct.pack(">III", 0x10000, 1, 16)
    n = struct.unpack(">H", whole[4:6])[0]; moved = bytearray(whole)
    for i in range(n): at = 20 + 16 * i; moved[at:at + 4] = struct.pack(">I", struct.unpack(">I", moved[at:at + 4])[0] + 16)
    broken("one of several", collection + bytes(moved), "ok")
    strange = []
    for i in range(300):
        b = bytearray(whole)
        for _ in range(rnd.choice([1, 3, 30])): b[rnd.choice([rnd.randrange(300), rnd.randrange(len(b))])] = rnd.randrange(256)
        said = run("read", put("x.ttf", bytes(b)))
        if said.startswith("status") or not said.strip(): strange.append((i, said))
    check("300 broken fonts stop nothing", not strange, strange[:3])
print("FAILED" if failed else "pass"); sys.exit(failed > 0)

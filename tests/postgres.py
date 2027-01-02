#!/usr/bin/env python3
"""postgres.py PORT [tls]: PostgreSQL, against a server that is made here, and that lies, breaks off, or is slow where it is told to.
`tests/postgres/real.py` does the same with the real one."""
import base64, build, concurrent.futures, hashlib, hmac, json, os, random, select, socket, ssl, struct, subprocess, sys, tempfile, threading, time
PORT = int(sys.argv[1]); TLS = sys.argv[2:] == ["tls"]; failed = 0; PASSWORD = "pen cil,=x"
HEAD = "module\npublic import Tsunagi public import TsunagiPostgres public import TsunagiPostgres.Tls\npublic section\nopen Tsunagi\n"
def check(n, ok, got=""):
    global failed; failed += not ok; print("ok  " if ok else "FAIL", n, "" if ok else str(got)[:1500])
def msg(kind, body=b""): return kind.encode() + struct.pack("!I", len(body) + 4) + body
def auth(n, body=b""): return msg("R", struct.pack("!I", n) + body)
def sha(k, m): return hmac.digest(k, m, "sha256")
def problem(code, text="no", more=b""): return msg("E", b"SERROR\0C" + code.encode() + b"\0M" + text.encode() + b"\0" + more + b"\0")
def names(*l): return msg("T", struct.pack("!H", len(l)) + b"".join(n.encode() + b"\0" + b"\0" * 18 for n in l))
def row(*l): return msg("D", struct.pack("!H", len(l)) + b"".join(struct.pack("!i", -1) if v is None else struct.pack("!I", len(v)) + v for v in l))
def done(tag, status="I"): return msg("C", tag.encode() + b"\0") + msg("Z", status.encode())
BOUND = msg("1") + msg("2"); NONE = BOUND + msg("n"); READY = msg("S", b"a\0b\0") + msg("K", b"12345678") + msg("Z", b"I")

class Gone(Exception): pass
ASKS = struct.pack("!II", 8, 80877103); trust = {}
def certificate(d, name, by=None, says="IP:127.0.0.1,DNS:localhost", days="9"):
    """d/NAME.pem and its key; signed by itself, or by another one."""
    subprocess.run(["openssl", "req", "-x509", "-newkey", "ec", "-pkeyopt", "ec_paramgen_curve:P-256", "-nodes", "-subj", f"/CN={name}", "-days", days, "-addext", f"subjectAltName={says}", *(["-CA", f"{d}/{by}.pem", "-CAkey", f"{d}/{by}.key", "-addext", "basicConstraints=critical,CA:FALSE"] if by else []), "-keyout", f"{d}/{name}.key", "-out", f"{d}/{name}.pem"], check=True, capture_output=True)
def shows(d, name): c = ssl.SSLContext(ssl.PROTOCOL_TLS_SERVER); c.load_cert_chain(f"{d}/{name}.pem", f"{d}/{name}.key"); return c
def safe(c, context=None):
    """What a server does first, if it does TLS."""
    if not TLS: return c
    b = b""
    while len(b) < 8:
        x = c.recv(8 - len(b))
        if not x: raise OSError("gone")
        b += x
    assert b == ASKS, b; c.sendall(b"S"); return (context or trust["context"]).wrap_socket(c, server_side=True, suppress_ragged_eofs=True)
class Server:
    """For one client. `login` and `answer` can be replaced; `cut`: after so many bytes it closes; `slices`: one byte at a time."""
    def __init__(self, port, login=None, answer=None, cut=None, slices=False, change=None, rounds=4096):
        self.l = socket.create_server(("127.0.0.1", port)); self.login, self.answer, self.cut, self.slices, self.change, self.rounds = login, answer, cut, slices, change, rounds
        self.one = threading.RLock()  # who writes: the answers and what a script says come from two threads, and must not lie in each other
        self.sent = 0; self.marks = []; self.got = b""; self.asked = []; self.t = threading.Thread(target=self.run, daemon=True); self.t.start()
    def read(self, n):
        b = b""
        while len(b) < n:
            x = self.s.recv(n - len(b))
            if not x: raise Gone
            b += x
        self.got += b; return b
    def message(self):
        k = self.read(1); return k.decode(), self.read(struct.unpack("!I", self.read(4))[0] - 4)
    def put(self, b):
        with self.one: self.put_(b)
    def put_(self, b):
        if self.change is not None and self.sent <= self.change < self.sent + len(b): i = self.change - self.sent; b = b[:i] + bytes([b[i] ^ 1]) + b[i + 1:]
        if self.cut is not None: b = b[:max(0, self.cut - self.sent)]
        self.sent += len(b)
        for x in ([b[i:i + 1] for i in range(len(b))] if self.slices else [b]):
            self.s.sendall(x)
            if self.slices: time.sleep(.0003)
        if self.cut is not None and self.sent >= self.cut: raise Gone
    def scram(self, second=None, last=None, first=None):
        """Does what the real one does. What is given takes the place of its messages."""
        self.put(first or auth(10, b"SCRAM-SHA-256-PLUS\0SCRAM-SHA-256\0\0")); k, b = self.message()
        assert k == "p" and b.startswith(b"SCRAM-SHA-256\0"); bare = b[18:].removeprefix(b"n,,"); nonce = bare.split(b"r=")[1]
        salt = b"0123456789abcdef"; r = nonce + b"+more"; said = b"r=" + r + b",s=" + base64.b64encode(salt) + b",i=%d" % self.rounds
        self.put(second(nonce) if second else auth(11, said)); k, b = self.message(); assert k == "p"
        ours, proof = b.rsplit(b",p=", 1); assert self.change is not None or ours == b"c=biws,r=" + r, ours
        salted = hashlib.pbkdf2_hmac("sha256", PASSWORD.encode(), salt, self.rounds); key = sha(salted, b"Client Key"); every = bare + b"," + said + b"," + ours
        self.knows = bytes(x ^ y for x, y in zip(base64.b64decode(proof), sha(hashlib.sha256(key).digest(), every))) == key
        if not self.knows and self.change is None: self.put(problem("28P01", "wrong password")); raise Gone
        self.put(last or auth(12, b"v=" + base64.b64encode(sha(sha(salted, b"Server Key"), every))) + auth(0) + READY)
    def run(self):
        try:
            self.s, _ = self.l.accept(); self.s.setsockopt(socket.IPPROTO_TCP, socket.TCP_NODELAY, 1); self.s.settimeout(20); self.s = safe(self.s)
            n = struct.unpack("!I", self.read(4))[0]; self.hello = self.read(n - 4)
            (self.login or (lambda s: s.put(auth(0) + READY)))(self); self.marks.append(self.sent)
            while True:
                k, b = self.message()
                if k == "X": break
                if k == "P": sql = b.split(b"\0")[1].decode()
                if k == "B": bound = b
                if k == "S": self.asked.append((sql, bound)); self.put(self.answer(sql, len(self.asked)) if self.answer else good(sql)); self.marks.append(self.sent)
        except (Gone, OSError): pass
        except Exception as e: self.wrong = e; print("FAIL the server here:", repr(e))
        finally:
            try: self.s.shutdown(socket.SHUT_WR); self.s.settimeout(1); self.s.recv(65536)
            except OSError: pass
            self.s.close()
    def end(self): self.l.close(); self.t.join(5)
def good(sql):
    if sql == "BEGIN": return NONE + done("BEGIN", "T")
    if sql in ("COMMIT", "ROLLBACK"): return NONE + done(sql)
    if sql.startswith(("SAVEPOINT", "RELEASE", "ROLLBACK TO")): return NONE + done(sql.split(" tsu")[0], "T")
    if sql.startswith("in"): return NONE + done("INSERT 0 1", "T")
    if sql.startswith("bad"): return problem("23505", "twice", b"nt_pkey\0Dmore\0") + msg("Z", b"E")
    return BOUND + names("a", "b") + row(b"1", None) + row("ü".encode(), b"") + done("SELECT 2")
def ask(d, port, *steps, seconds=5, password=PASSWORD, database=None, limit=20):
    t = time.time()
    try: r = subprocess.run([f"{d}/ask", *steps], env={**({"TRUST": trust["pem"], **build.names("127.0.0.1:1")} if TLS else {}), "SECONDS": str(seconds), "PASSWORD": password, "DATABASE": database or f"127.0.0.1:{port}"}, capture_output=True, text=True, timeout=limit)
    except subprocess.TimeoutExpired: return "it hangs", -1, time.time() - t
    return r.stdout + r.stderr, r.returncode, time.time() - t
def once(d, *steps, port=PORT, seconds=5, password=PASSWORD, **how):
    s = Server(port, **how); r = ask(d, port, *steps, seconds=seconds, password=password); s.end(); return r, s
q = lambda sql, *v: "\t".join(["q", sql, *v])

with tempfile.TemporaryDirectory() as d:
    if TLS: certificate(d, "ca"); certificate(d, "leaf", "ca"); trust.update(context=shows(d, "leaf"), pem=open(d + "/ca.pem").read())
    # First, as this also builds the library anew. What only asks Lean takes it as it lies there.
    ok, out = build.build(d, "ask", open(os.path.dirname(os.path.abspath(__file__)) + "/postgres/Ask.lean").read(), HEAD); check("the program", ok, out)
    if not ok: sys.exit(1)
    if not TLS:
        # The calculations, compared with Python.
        rnd = random.Random(1); datas = [bytes(rnd.randrange(256) for _ in range(n)) for n in [*range(0, 135), 1000, 1001]]
        lean = lambda b: '(at_ "' + b.hex() + '")'
        N = "List Nat"; M = "List (Option Nat)"; S = "List String"; G = "List (List Nat)"; O = "List (Option String)"
        LISTS = [(t, b.encode(), w) for t, b, w in [(N, "{}", "some []"), (N, "{1,22}", "some [1, 22]"), (N, "[0:1]={1,22}", "some [1, 22]"), (N, "{NULL}", "none"), (M, "{1,NULL}", "some [some 1, none]"), (N, "{x}", "none"),
            (S, r'{a,"b c","","a\"b\\c","NULL","{1,2}","x,y","}"}', r'some ["a", "b c", "", "a\"b\\c", "NULL", "{1,2}", "x,y", "}"]'), (O, '{NULL,"NULL"}', 'some [none, some "NULL"]'), (S, "{ü,日本}", 'some ["ü", "日本"]'),
            (G, "{{1,2},{3,4}}", "some [[1, 2], [3, 4]]"), (G, "[1:1][0:1]={{1,2}}", "some [[1, 2]]"), (G, "{}", "some []"), ("List (List (List Nat))", "{{{1},{2}}}", "some [[[1], [2]]]"), (S, "{{a}}", "none"), (G, '{"{1}"}', "none"), (G, "{1}", "none"), ("Array Nat", "{5}", "some #[5]"),
            ("List (Option (List Nat))", "{{1}}", "some [some [1]]")]
            + [(S, x, "none") for x in ["", "{", "}", "{a", "a}", "{a}}", "{a}x", "{,}", "{a,}", "{,a}", '{"a}', '{"a"b}', '{a"b"}', '{"a""b"}', '{"a\\"}', "{a\\b}", "[0:1]", "[0:1]=", "[0:1]={", "[", "a", '{"a"', "{a{b}}", "{{a}b}", "{a},{b}"]]]
        # Floats, as numbers of 64 bits: near and far, the smallest, powers of two and what stands beside them. Then texts, also those that lie just between two.
        bits = lambda x: struct.unpack("!Q", struct.pack("!d", x))[0]; floats = [0, 1 << 63, 1, 2, (1 << 52) - 1, 1 << 52, (0x7ff << 52) - 1, 0x7ff << 52, 0xfff << 52, 0x7ff8 << 48] + [bits(x) for x in (0.1, 0.5, 1.5, 100.0, 1e15, 1e16, 1e22, 1e23, 123456789.125, -2.5, 5e-324, 1 / 3)]
        floats += [(e << 52) + k for e in range(1, 2047, 41) for k in (-1, 0, 1)] + [rnd.randrange(0x7ff << 52) | rnd.randrange(2) << 63 for _ in range(1500)] + [bits(rnd.uniform(-1000, 1000)) for _ in range(500)] + [bits(round(rnd.uniform(-1000, 1000), 2)) for _ in range(300)]
        def middle(b):
            """The number just between two floats, and one that is a little more, in all their digits."""
            from fractions import Fraction; x = [Fraction(struct.unpack("!d", struct.pack("!Q", k))[0]) for k in (b, b + 1)]; m = sum(x) / 2; n = m.denominator.bit_length() - 1; return [f"{m.numerator * 5 ** n}e-{n}", f"{m.numerator * 5 ** n}1e-{n + 1}", f"{m.numerator * 5 ** n * 10 - 1}e-{n + 1}"]
        words = ["1e+20", "1E5", "1e", "e5", "1e+-5", "1e-+5", "", "-", ".5", "5.", "1.5e-07", "-0", "+1", "1_0", "inf", "Infinity", "-Infinity", "NaN", "1e400", "1e-400", "1e999999999999", "0e5", "1 ", "0x1", "1.7976931348623157e+308", "1.7976931348623159e+308", "2.4703282292062327e-324", "2.4703282292062328e-324"]
        words += [m for b in [0, 1, (1 << 52) - 1, 1 << 52, bits(1.0), bits(0.1), bits(1e23), (0x7fe << 52) + 5] + [rnd.randrange(0x7fe << 52) for _ in range(60)] for m in middle(b)]
        open(d + "/floats", "w").write("\n".join(map(str, floats))); open(d + "/words", "w").write("\n".join(words))
        def read_(w):
            if w in ("Infinity", "-Infinity", "NaN"): return str(bits(float(w)))
            import re
            if not re.fullmatch(r"-?[0-9]+(\.[0-9]+)?(e[-+]?[0-9]+)?", w) or len(w.split("e")[-1]) > 9 and "e" in w or float(w) == float("inf"): return "-"
            return str(bits(float(w)))
        # What a log may show of a problem: never a value.
        ok, out = build.check(d, "problems", """def said (code message : String) (more : postgres.Problem := {}) : String := { more with code, message, detail := "Key (name)=(SECRET) exists.", hint := "SECRET", context := "SECRET" : postgres.Problem }.safeText
#guard said "23505" "duplicate key value violates unique constraint \\"a\\"" { table := "guest", constraint := "a" } == "23505: duplicate key value violates unique constraint \\"a\\" (table guest, constraint a)"
#guard said "22P02" "invalid input syntax for type integer: SECRET" { column := "age" } == "22P02 (column age)"
#guard ["42601", "42602", "42622", "22001", "P0001", "XX000", "2", "99999"].all fun code => said code "SECRET" == code
#guard said "" "SECRET" == "a problem without a code"
#guard said "40P01" "deadlock detected" == "40P01: deadlock detected"
#guard ({ code := "22P02", message := "SECRET", detail := "SECRET" : postgres.Problem } |> log.shown) matches .text "22P02"
""", HEAD.replace("import TsunagiPostgres ", "import TsunagiPostgres public meta import TsunagiPostgres ")); check("a problem in a log has no value in it", ok, out)
        ok, out = build.check(d, "floats", f"""#eval do for l in (← IO.FS.lines "{d}/floats") do let s := postgres.floatText (.ofBits (.ofNat l.toNat!)); IO.println s!"= {{s}} {{((postgres.floatIn s).map Float.toBits).getD 1}}"
#eval do for l in ((← IO.FS.readFile "{d}/words").splitOn "\\n") do IO.println s!"= {{((postgres.floatIn l).map fun (f : Float) => toString f.toBits).getD "-"}}"
""", HEAD.replace("import TsunagiPostgres ", "import TsunagiPostgres public meta import TsunagiPostgres ")); l = [x[2:] for x in out.splitlines() if x.startswith("= ")]
        import decimal
        def fits(b, line):
            text, back = line.split(" "); x = struct.unpack("!d", struct.pack("!Q", b))[0]
            # The same again, for us and for Python. And as short as Python has it; the smallest ones and powers of two may be longer.
            return int(back) == b and (x != x or bits(float(text)) == b) and (b % (1 << 52) == 0 or b >> 52 & 2047 in (0, 2047) or decimal.Decimal(text) == decimal.Decimal(repr(x)))
        check(f"{len(floats)} floats are written", ok and len(l) == len(floats) + len(words) and all(map(fits, floats, l)), [(b, x) for b, x in zip(floats, l) if not fits(b, x)][:5] or out[-1500:])
        check(f"{len(words)} floats are read", l[len(floats):] == [read_(w) for w in words], [(w[:60], g, read_(w)) for w, g in zip(words, l[len(floats):]) if g != read_(w)][:5])
        ok, out = build.check(d, "sums", "def at_ (s : String) : ByteArray := (postgres.bytesIn (\"\\\\x\" ++ s).toUTF8).get!\ndef hex (b : ByteArray) : String := String.fromUTF8! (hex.encode b)\n"
            + "".join(f"#eval IO.println s!\"= {{hex (sha256.hash {lean(b)})}} {{hex (sha256.mac {lean(b)} {lean(b[::-1])})}} {{base64.encode {lean(b)}}} {{(base64.decode (base64.encode {lean(b)})).map hex}}\"\n" for b in datas)
            + "".join(f"#eval IO.println s!\"= {{hex (sha256.stretch {lean(p)} {lean(s)} {n})}}\"\n" for p, s, n in [(b"p", b"s", 1), (b"pencil", b"salt" * 9, 2), (b"x" * 70, b"", 7)])
            + "".join(f"#eval IO.println s!\"= {{(base64.decode \"{t}\").isSome}}\"\n" for t in ["", "QQ==", "QR==", "QQ=", "QQ", "Q", "QQ==QQ==", "Q Q=", "QUJD", "QUJ-", "===="])
            + """open postgres in
#eval IO.println s!"= {[Column.read (α := Nat) (Value.nat 12).written, Column.read (Value.nat 0).written, Column.read (Value.int (-1)).written, Column.read (Value.text "").written, Column.read none]}"
open postgres in
#eval IO.println s!"= {[Column.read (α := Int) (Value.int (-12)).written, Column.read (Value.nat 3).written, Column.read (Value.text "1.5").written]} {[Column.read (α := Bool) (Value.bool true).written, Column.read (Value.bool false).written, Column.read (Value.text "true").written]}"
open postgres in
#eval IO.println s!"= {(Column.read (α := Option Nat) none, Column.read (α := Option Nat) (Value.nat 1).written, Column.read (α := Option Nat) (Value.text "x").written, Column.read (α := String) none)}"
open postgres in
#eval IO.println s!"= {[Column.read (α := ByteArray) (some "\\\\x0".toUTF8), Column.read (some "\\\\xAB".toUTF8), Column.read (some "00".toUTF8), Column.read (some "\\\\x".toUTF8)].map (·.map (·.size))} {Column.read (α := String) (some ⟨#[0xff]⟩)}"
open postgres in
#eval IO.println s!"= {["2026-12-27", "2024-02-29", "0001-01-01", "2026-02-29", "2026-13-01", "2026-00-01", "2026-01-00", "0000-01-01", "infinity", "-infinity", "12026-01-01", "0044-03-15 BC", "2026-1-1", "27.12.2026", "2026-12-27 ", "", "２０２６-01-01"].map fun s => ((Column.read (some s.toUTF8) : Option Std.Time.PlainDate).map dateText).getD "-"}"
open postgres in
#eval IO.println s!"= {["01:02:03", "01:02:03.12", "23:59:59.999999", "24:00:00", "23:59:60", "01:60:00", "01:02", "01:02:03.", "01:02:03.1234567", "01:02:03+00", "1:02:03", "-1:02:03", ""].map fun s => ((Column.read (some s.toUTF8) : Option Std.Time.PlainTime).map timeText).getD "-"}"
open postgres in
#eval IO.println s!"= {["2026-12-27 01:02:03.5", "2026-12-27 01:02:03+00", "2026-12-27", "infinity", "0044-03-15 01:02:03 BC", "2026-12-27T01:02:03"].map fun s => (Column.read (some s.toUTF8) : Option Std.Time.PlainDateTime).isSome}"
open postgres in
#eval IO.println s!"= {["1970-01-01 00:00:00+00", "1970-01-01 09:00:00+09", "1970-01-01 05:30:00.25+05:30", "1969-12-31 20:29:08-03:30:52", "1970-01-01 00:00:00", "infinity", "1970-01-01 00:00:00+", "1970-01-01 00:00:00+9", "1970-01-01 00:00:00+00+00", "1970-01-01 00:00:00+00 BC", "1970-01-01 00:00:00+01:60"].map fun s => (Column.read (some s.toUTF8) : Option Std.Time.Timestamp).map (·.toNanosecondsSinceUnixEpoch.val)}"
open postgres in
#eval IO.println s!"= {(Column.read (α := Option Std.Time.Timestamp) none).isSome} {(Column.read (α := Std.Time.Timestamp) none).isSome}"
open postgres in
#eval let p := problemIn "SERROR\\x00C42703\\x00Mno column\\x00Dmore\\x00Htry this\\x00P8\\x00Wline 1\\nline 2\\x00sweb\\x00tguest\\x00cname\\x00npk\\x00\\x00".toUTF8; IO.println s!"= {p.text}|{p.hint}|{p.position}|{p.table}|{p.column}|{p.constraint}|{p.context.length}"
open postgres in
#eval let p := problemIn "C42601\\x00Mno\\x00Px\\x00\\x00".toUTF8; IO.println s!"= {p.text}|{p.position}"
open postgres in
#eval IO.println s!"= {["Guest", "a\\"b", "x\\"; drop table t --", "日本", "", "a\\x00b", String.ofList (List.replicate 63 'a'), String.ofList (List.replicate 64 'a'), String.ofList (List.replicate 32 'é')].map fun s => ((quoted s).map Sql.text |>.map fun q => if q.length > 60 then s!"{q.length}" else q).getD "-"}"
open postgres in
#eval IO.println s!"= {[[], [("statement_timeout", "5"), ("search_path", "")], [("", "x")], [("a\\x00b", "x")], [("a", "x\\x00user\\x00y")], [("TimeZone", "x")], [("DATESTYLE", "x")], [("client_encoding", "x")], [("bytea_output", "x")], [("options", "x")], [("replication", "x")], [("user", "x")], [("database", "x")], [("_pq_.a", "x")], [("a", String.ofList (List.replicate 9000 'a'))]].map fun l => match hello "u" "d" l with | .ok b => s!"{b.size}" | .error e => e}"
""" + "".join(f"#eval IO.println s!\"= {{repr ((postgres.Column.read (some {lean(b)}) : Option ({t})))}}\"\n" for t, b, _ in LISTS) + """
open postgres in
#eval IO.println s!"= {(Value.list [.nat 1, .null, .text "NULL", .text "", .bool true, .bytes ⟨#[1]⟩, .list [], .list [.int (-1), .text "{}"], .json (.object [("a", .list [1.5, .null])])]).written.map fun b => hex.encode b |> String.fromUTF8!}"
#print axioms Tsunagi.postgres.take_message
#print axioms Tsunagi.postgres.Sql.text_with
#print axioms Tsunagi.postgres.Sql.count_values
""", HEAD.replace("import TsunagiPostgres ", "import TsunagiPostgres public meta import TsunagiPostgres "))
        got = [l[2:] for l in out.splitlines() if l.startswith("= ")]
        want = [f"{hashlib.sha256(b).hexdigest()} {sha(b, b[::-1]).hex()} {base64.b64encode(b).decode()} (some {b.hex()})" for b in datas]
        want += [hashlib.pbkdf2_hmac("sha256", p, s, n).hex() for p, s, n in [(b"p", b"s", 1), (b"pencil", b"salt" * 9, 2), (b"x" * 70, b"", 7)]]
        want += [str(b).lower() for b in [True, True, False, False, False, False, False, False, True, False, False]]
        want += ["[(some 12), (some 0), none, none, none]", "[(some -12), (some 3), none] [(some true), (some false), none]", "((some none), ((some (some 1)), (none, none)))", "[none, none, none, (some 0)] none"]
        want += ["[" + ", ".join(["2026-12-27", "2024-02-29", "0001-01-01"] + ["-"] * 14) + "]", "[" + ", ".join(["01:02:03.000000", "01:02:03.120000", "23:59:59.999999"] + ["-"] * 10) + "]", "[true, false, false, false, false, false]",
                 "[" + ", ".join(["(some 0)", "(some 0)", "(some 250000000)", "(some 0)"] + ["none"] * 7) + "]", "true false"]
        cannot = [f"{n} cannot be set here" for n in ("TimeZone", "DATESTYLE", "client_encoding", "bytea_output", "options", "replication", "user", "database", "_pq_.a")]; plain = 9 + sum(len(x) + 1 for x in "user u database d client_encoding UTF8 bytea_output hex DateStyle ISO TimeZone UTC".split())
        want += ["42703: no column (more) at sign 8 hint: try this|try this|(some 8)|guest|name|pk|13", "42601: no|none", '["Guest", "a""b", "x""; drop table t --", "日本", -, -, 65, -, -]',
                 "[" + ", ".join([str(plain), str(plain + 18 + 2 + 12 + 1), "a setting needs a name"] + ["there is a zero in a name or a setting"] * 2 + cannot + ["the names and the settings are too long"]) + "]"]
        want += [w for *_, w in LISTS] + ["(some " + br'{"1",NULL,"NULL","","t","\\x01",{},{"-1","{}"},"{\"a\":[15e-1,null]}"}'.hex() + ")"]
        check(f"{len(want)} calculations", ok and got == want, [(g, w) for g, w in zip(got, want) if g != w] or out[-1500:])
        l = [l for l in out.splitlines() if "depends on axioms" in l]; check("the proofs use only the three axioms", len(l) + out.count("does not depend on any axioms") == 3 and all(set(x.split("[")[-1].rstrip("]").split(", ")) <= {"propext", "Classical.choice", "Quot.sound"} for x in l), out[-900:])

        # What must not build.
        PART = """tsu part save (conn : postgres.ready, sql : postgres.Sql) -> saved (conn : postgres.ready) | not (conn : postgres.ready) | unknown | lost
  postgres.begin seconds=5
    | lost => return lost
  postgres.queryIn seconds=5
    | refused =>
      postgres.undo seconds=5
        | lost => return lost
      return not
    | lost => return lost
  postgres.commit seconds=5
    | refused => return not
    | unknown => return unknown
  return saved
"""
        ok, out = build.check(d, "right", PART, HEAD); check("a transaction builds", ok, out)

        EARS = """tsu part hear_ (conn : postgres.ready, channels : texts, sql : postgres.Sql) -> done
  postgres.listen seconds=5
    | refused => postgres.close; return done
    | lost => return done
  postgres.waitNotices seconds=5
    | lost => return done
    | none => postgres.closeListening; return done
  postgres.closeListening
  return done
"""
        ok, out = build.check(d, "right", EARS, HEAD); check("to listen builds", ok, out)
        for n, a, b, words in [("a question while it listens", "  postgres.waitNotices", "  postgres.query seconds=5\n    | lost | refused => return done\n  postgres.waitNotices", "postgres.listening"), ("nobody asks whether it is lost", "seconds=5\n    | lost => return done\n    | none", "seconds=5\n    | none", "lost"), ("the ears stay open", "  postgres.closeListening\n  return done\n", "  return done\n", "postgres.listening")]:
            assert a in EARS; ok, out = build.check(d, "wrong", EARS.replace(a, b, 1), HEAD); check("refused: " + n, not ok and words in out, out)

        # Plans in Lean, with a function in place of the server.
        # `sql!`: what the server gets, and what is wrong at its line. On the left is how it is written in Lean.
        SQL = [(r"select {name} {1}", "select $1 $2"), (r"a{1}b{2}{3}4", "a $1 b $2 $3 4"), (r"{1}::int", "$1::int"), (r"({1},{2})", "($1,$2)"), (r"'it''s' {1}", "'it''s' $1"), (r"'\{1}' {1}", "'{1}' $1"), (r"e'a\\'b' {1}", r"e'a\'b' $1"), (r"'a\\' {1}", r"'a\' $1"), (r"me'a\\' {1}", r"me'a\' $1"),
            (r'\"a\"\"b\" {1}', '"a""b" $1'), (r"$$ ' $$ {1}", "$$ ' $$ $1"), (r"$a$ $$ ' $b$ $a$ {1}", "$a$ $$ ' $b$ $a$ $1"), (r"a$b {1}", "a$b $1"), (r"/* ' /* */ ' */ {1}", "/* ' /* */ ' */ $1"), (r"-- '\n{1}", "-- '\n$1"), (r"1 - {1}", "1 - $1"), (r"{part} and {part}", "a = $1 and a = $2"), (r'x {postgres.Sql.join sql!" or " [part, part, part]}', "x a = $1 or a = $2 or a = $3"), (r"{column}", '"C""x"'), (r"é{1}é", "é $1 é"), ("", "")]
        WRONG = [(t, "between quotation marks") for t in [r"'{1}'", r"'a {1} b'", r'\"{1}\"', r"$$ {1} $$", r"$a$ $$ {1} $a$", r"'''{1}'", r"'\\' '{1}'", r"E'\\'{1}'"]] + [(r"-- {1}", "in a comment"), (r"/* /* */ {1} */", "in a comment"), (r"a = $1", "there are no `$1` here"),
            (r"'a", "is not closed"), (r"'a''", "is not closed"), (r"$x$ a $$", "is not closed"), (r"a -- b", "ends in a comment"), (r"{fun x : Nat => x}", "failed to synthesize")]
        ok, out = build.check(d, "sql", "def part : postgres.Sql := sql!\"a = {5}\"\ndef column := (postgres.quoted \"C\\\"x\").get!\ndef name := \"'; drop table t --\"\n" + "".join(f"#eval IO.println s!\"= {{hex.text (sql!\"{t}\" : postgres.Sql).text.toUTF8}} {{(sql!\"{t}\" : postgres.Sql).values.length}}\"\n" for t, _ in SQL)
            + """/-- Whatever people write, the server gets the same text. -/
example (n m : String) (a b : Nat) : (sql!"select {n} where {a} = any({[a]})" : postgres.Sql).text = (sql!"select {m} where {b} = any({[b, b]})" : postgres.Sql).text := rfl
""", HEAD.replace("import TsunagiPostgres ", "import TsunagiPostgres public meta import TsunagiPostgres "))
        import re; got = [(bytes.fromhex(l.split(" ")[1]).decode() if l.split(" ")[1] else "", int(l.split(" ")[2])) for l in out.splitlines() if l.startswith("= ")]; want = [(w, len(re.findall(r"\$\d", w))) for _, w in SQL]
        check(f"{len(want)} texts of sql!", ok and got == want, [(g, w) for g, w in zip(got, want) if g != w] or out)
        ok, out = build.check(d, "wrongsql", "".join(f"#check (sql!\"{t}\" : postgres.Sql)\n" for t, _ in WRONG), HEAD); said = {}
        for m in re.finditer(r"wrongsql\.lean:(\d+):\d+: error[^\n]*", out): said.setdefault(int(m[1]) - HEAD.count("\n") - 1, m[0])
        check(f"{len(WRONG)} that are wrong", all(w in said.get(i, "") for i, (_, w) in enumerate(WRONG)), [(t, said.get(i)) for i, (t, w) in enumerate(WRONG) if w not in said.get(i, "")])
        for n, t in [("a text that was put together", 's!"select {1}"'), ("a text", '"select 1"'), ("a text in brackets", '⟨"select 1"⟩'), ("two texts", '("a" ++ "b")')]:
            ok, out = build.check(d, "wrong", f"def f : postgres.Db postgres.Rows := postgres.Db.query {t}\n", HEAD); check("refused: " + n, not ok and "postgres.Sql" in out, out)
        ok, out = build.check(d, "wrong", "tsu function f (name : text) -> ok (sql : text) := ok (\"select \" ++ name)\ntsu part p (conn : postgres.ready, name : text) -> done (conn : postgres.ready) | gone\n  f\n  postgres.query seconds=5\n    | lost => return gone\n    | refused | rows => return done\n", HEAD); check("refused: a text in a part", not ok and "needs sql: postgres.Sql, but 'sql' is text" in out, out)

        PLAN = """def take (n : Nat) : postgres.Db Nat := do
  let some have_ ← postgres.Db.one? sql!"select" (·.get 0) | .failed "nothing there"
  if have_ < n then .failed s!"only {have_}"
  match ← postgres.Db.tryQuery sql!"update {have_ - n}" with
  | .ok _ => return have_ - n
  | .error p => return p.code.length
def one (s : Nat) (sql : postgres.Sql) : Except postgres.Problem postgres.Rows × Nat :=
  if sql.text == "select" then (.ok (.of (if s == 0 then [] else if s == 1 then [[.nat 1], [.nat 1]] else [[.nat s]])), s)
  else if s == 50 then (.error { code := "23505" }, s) else (.ok (.of [] "UPDATE 1"), match sql.values with | [.nat n] => n | _ => 0)
#eval IO.println s!"= {[(30, 100), (30, 20), (30, 0), (0, 1), (20, 50)].map fun (n, s) => match (take n).pretend one s with | (.ok a, s) => s!"{a}/{s}" | (.error e, s) => s!"{e}/{s}"}"
def spend (n : Nat) : postgres.Db Nat := do
  let left ← postgres.Db.change sql!"a {n}"
  if left < n then .failed "too much"
  return left - n
theorem spend_ok {σ : Type} (answer : σ → postgres.Sql → Except postgres.Problem postgres.Rows × σ) (s : σ) (n m : Nat)
    (h : ((spend n).pretend answer s).1 = .ok m) : ∃ rows t, answer s sql!"a {n}" = (.ok rows, t) ∧ rows.count = m + n := by
  simp only [spend, postgres.Db.change, postgres.Db.query, bind, pure, postgres.Db.bind, postgres.Db.pretend] at h
  split at h
  · rename_i rows t e
    refine ⟨rows, t, e, ?_⟩
    split at h <;> simp_all [postgres.Db.pretend]
    omega
  · simp at h
example (x : postgres.Db Nat) : (do let a ← x; pure a) = x := by simp
/-- What comes after `undone` is not kept either. -/
example (f : Nat → postgres.Db Nat) : (do let a ← postgres.Db.undone 5; let b ← f a; .undone b) = (f 5 >>= .undone).dropped := rfl
#eval IO.println s!"= {match ((do postgres.Db.undone (); return 5 : postgres.Db Nat).pretend one 7) with | (.ok n, s) => s!"{n}/{s}" | _ => ""}"
"""
        ok, out = build.check(d, "plans", PLAN, HEAD.replace("import TsunagiPostgres ", "import TsunagiPostgres public meta import TsunagiPostgres "))
        check("plans without a server, and a proof about one", ok and "= [70/70, only 20/20, nothing there/0, the database has more than one row where there should be one/1, 5/50]" in out and "= 5/7" in out, out)
        SAVE = """tsu plans sums of Nat
def two : sums.Plan := do return (← postgres.Db.change sql!"a") + (← postgres.Db.change sql!"b")
tsu function make -> ok (plan : sums.Plan) := ok two
tsu part both -> done | not
  make
  sums.poolRun seconds=5
    | failed | refused | none | lost => return not
    | unknown => return not
  return done
"""
        ok, out = build.check(d, "plan", SAVE, HEAD); check("a plan builds", ok, out)
        for n, a, b, words in [("nobody asks what `unknown` means after a plan", "    | unknown => return not\n", "", "unknown"), ("a plan of another type", "two : sums.Plan := do return", "two : postgres.Db String := do return toString <|", "postgres.Db String"),
                               ("the same plans twice", "def two", "tsu plans sums of Nat\ndef two", "already"), ("a type that is not there", "of Nat", "of Nut", "Nut")]:
            assert a in SAVE; ok, out = build.check(d, "wrong", SAVE.replace(a, b, 1), HEAD); check("refused: " + n, not ok and words in out, out)
        for n, a, b, words in [
            ("commit is forgotten", "  postgres.commit seconds=5\n    | refused => return not\n    | unknown => return unknown\n", "", "postgres.begun"),
            ("nobody asks what `unknown` means", "    | unknown => return unknown\n", "", "unknown"),
            ("commit after something was refused", "      postgres.undo seconds=5\n        | lost => return lost\n", "      postgres.commit seconds=5\n        | refused => return not\n        | unknown => return unknown\n", "postgres.spoilt"),
            ("closed in a transaction", "  postgres.commit", "  postgres.close\n  postgres.commit", "postgres.begun"),
            ("the connection itself is closed", "  postgres.commit", "  close it=conn\n  postgres.commit", "handle"),
            ("query in a transaction", "queryIn", "query", "postgres.begun"),
            ("the state is opened outside", "  postgres.begin", "  postgres.ready.open it=conn\n  postgres.begin", "postgres.ready"),
            ("two transactions at once", "  postgres.queryIn", "  postgres.begin seconds=5\n    | lost => return lost\n  postgres.queryIn", "postgres.begun")]:
            assert a in PART; ok, out = build.check(d, "wrong", PART.replace(a, b, 1), HEAD); check("refused: " + n, not ok and words in out, out)

    ALL = [q("select"), "begin", q("in", "sx"), "commit", "begin", q("bad"), "begin", "rollback"]
    WANT = "rows 1|NULL;ü| [SELECT 2]\nbegun\nrows  [INSERT 0 1]\nkept\nbegun\nrefused 23505 twice [t_pkey]\nundone\nbegun\nrolled back\n"
    (out, code, _), s = once(d, *ALL, login=Server.scram); check("all of it", (out, code) == (WANT, 0) and s.knows and not s.t.is_alive(), out)
    check("the password is not sent", PASSWORD.encode() not in s.got and b"database\0postgres\0" in s.hello)
    check("how times are written is settled", b"\0DateStyle\0ISO\0TimeZone\0UTC\0" in s.hello, s.hello)
    (out, code, _), s = once(d, *ALL, login=Server.scram, slices=True); check("byte by byte", (out, code) == (WANT, 0), out)
    seen = set()
    for _ in range(5): _, s = once(d, login=Server.scram); seen.add(s.got.split(b"r=")[1][:24])
    check("another number each time", len(seen) == 5, seen)
    (out, code, _), s = once(d, q("select $1 $2 $3 $4 $5 $6", "s$1'; drop", "0", "n5", "i-5", "bf", "x00ff"))
    check("values", s.asked[0][1] == b"\0\0\0\0\0\6" + b"".join(struct.pack("!i", -1) if v is None else struct.pack("!I", len(v)) + v for v in [b"$1'; drop", None, b"5", b"-5", b"f", b"\\x00ff"]) + b"\0\0", s.asked)
    (out, code, _), s = once(d, login=Server.scram, password="other"); check("a wrong password", code == 3 and "28P01" in out, out)
    for p, n in [("", "no password"), ("ü", "a password that is not ASCII")]:
        (out, code, _), s = once(d, login=Server.scram, password=p); check(n, code == 4 and "ASCII" in out, out)
    for a in [] if TLS else ["192.0.2.1:5432", "[2001:db8::1]:5432"]: out, code, _ = ask(d, 0, database=a); check(f"not without TLS: {a}", code == 4 and "needs TLS" in out, out)
    out, code, _ = ask(d, PORT); check("nobody is there", code == 4, out)

    # Servers that do not know the password, or want to get it. None of them may be believed.
    first = lambda b: lambda s: s.put(b)
    LIES = {
     "wants it in the clear": lambda s: (s.put(auth(3)), s.message()), "wants it as MD5": lambda s: (s.put(auth(5, b"salt")), s.message()), "wants GSS": first(auth(7)),
     "only with TLS": first(auth(10, b"SCRAM-SHA-256-PLUS\0\0")), "says yes in the middle": lambda s: s.scram(second=lambda n: auth(0) + READY),
     "leaves out its proof": lambda s: s.scram(last=auth(0) + READY), "a proof of nothing": lambda s: s.scram(last=auth(12, b"v=") + auth(0) + READY),
     "a wrong proof": lambda s: s.scram(last=auth(12, b"v=" + base64.b64encode(b"\0" * 32)) + auth(0) + READY), "an error as proof": lambda s: s.scram(last=auth(12, b"e=other-error") + auth(0) + READY),
     "a number that is not ours": lambda s: s.scram(second=lambda n: auth(11, b"r=" + b"x" * 40 + b",s=QUJD,i=4096")), "nothing added to our number": lambda s: s.scram(second=lambda n: auth(11, b"r=" + n + b",s=QUJD,i=4096")),
     "no salt": lambda s: s.scram(second=lambda n: auth(11, b"r=" + n + b"x,s=???,i=4096")), "ready at once": first(READY), "nonsense": first(b"HTTP/1.1 400 Bad Request\r\n\r\n"),
     "ready in a transaction": first(auth(0) + msg("Z", b"T")), "yes twice": first(auth(0) + auth(0) + READY), "talks without end": lambda s: [s.put(msg("N", b"x" * 60000)) for _ in range(10)],
     **{f"{i} rounds": (lambda i: lambda s: s.scram(second=lambda n: auth(11, b"r=" + n + b"x,s=QUJD,i=%d" % i)))(i) for i in (0, 1, 4095, 100001, 10 ** 12)}}
    for n, f in LIES.items():
        (out, code, t), s = once(d, "begin", login=f); check("not believed: " + n, code == 4 and "begun" not in out and t < 3 and PASSWORD.encode() not in s.got, (out, code, t))
        # With our proof and few rounds, it could look for the password. So it gets none unless its own message was in order.
        if "proof" not in n: check("gets no proof: " + n, b"p=" not in s.got, s.got)
    (out, code, t), s = once(d, login=lambda s: time.sleep(4), seconds=1); check("silent at the beginning", code == 4 and "in time" in out and t < 3, (out, t))
    (out, code, _), s = once(d, login=first(problem("3D000", "no such database"))); check("refused at the beginning", code == 3 and "3D000" in out, out)

    # Answers that make no sense: the connection must end, and nothing may look as if it were an answer.
    BAD = {"an unknown kind": msg("?") + done("X"), "too short a length": b"C\0\0\0\3", "a very long one": b"D\x7f\xff\xff\xff", "a negative one": b"D\xff\xff\xff\xff",
     "too few in a row": names("a", "b") + row(b"1") + done("X"), "a row without names": row(b"1") + done("X"), "a row that is cut": names("a") + msg("D", b"\0\1\0\0\0\5ab") + done("X"),
     "a row with more behind": names("a") + msg("D", b"\0\1\0\0\0\1ab") + done("X"), "names that are cut": msg("T", b"\0\1a\0xx") + done("X"), "no end of the tag": msg("C", b"X") + msg("Z", b"I"),
     "ready without an answer": msg("Z", b"I"), "an unknown state": done("X", "?"), "a long state": msg("C", b"X\0") + msg("Z", b"II"), "a transaction from nowhere": done("X", "T"), "an error and no error": done("X", "E"),
     "COPY in": msg("G", b"\0\0\0"), "COPY out": msg("H", b"\0\0\0"), "a password": auth(3), "more than there may be": names("a") + row(b"x" * 9000000) * 2 + done("X")}
    for n, b in BAD.items():
        (out, code, t), s = once(d, q("select"), q("select"), answer=lambda *_: b); check("lost: " + n, code == 5 and out.startswith("lost") and len(s.asked) == 1 and t < 3, (out, code, t))
    # Just so many bytes, and one more. The limit goes with the connection through a transaction.
    size = len(good("select"))
    for less in (0, 1):
        for n, l in [("at once", [f"limit\t{size - less}", q("select")]), ("after a transaction", [f"limit\t{size - less}", "begin", q("in"), "commit", "begin", q("bad"), q("select")])]:
            (out, code, _), s = once(d, *l); check(f"a limit of {size - less}, {n}", (code == 0 and "SELECT 2" in out) if less == 0 else (code == 5 and f"longer than {size - 1} bytes" in out and "SELECT 2" not in out), out)
    (out, code, _), s = once(d, "limit\t20000000", q("select"), answer=lambda *_: BAD["more than there may be"]); check("a higher limit", code == 0 and "9000000 bytes" in out, out[:300])
    (out, code, _), s = once(d, "begin", q("in"), q("in"), answer=lambda sql, n: good(sql) if n < 2 else NONE + done("ROLLBACK", "I")); check("lost: the transaction is gone", code == 5 and "begun or ended" in out, out)
    (out, code, _), s = once(d, "begin", "commit", q("select"), answer=lambda sql, n: NONE + done("ROLLBACK") if sql == "COMMIT" else good(sql)); check("COMMIT that was none", code == 0 and "refused" in out and "kept" not in out and "SELECT 2" in out, out)
    (out, code, _), s = once(d, "begin", "commit", q("select"), answer=lambda sql, n: problem("23505", "late") + msg("Z", b"I") if sql == "COMMIT" else good(sql)); check("COMMIT is refused", code == 0 and "refused 23505" in out and "kept" not in out and "SELECT 2" in out, out)
    (out, code, _), s = once(d, "begin", "commit", answer=lambda sql, n: NONE + done("COMMIT", "T") if sql == "COMMIT" else good(sql)); check("COMMIT, and it is still open", code == 5 and "unknown" in out and "kept" not in out, out)
    extra = msg("N", b"Snotice\0\0") + msg("S", b"x\0y\0") + msg("A", b"1234a\0b\0")
    def noisy(sql, n):
        b, out = good(sql), extra
        while b: k = 1 + struct.unpack("!I", b[1:5])[0]; out += b[:k] + extra; b = b[k:]
        return out + extra[:7]  # its end comes with the next answer
    whole = lambda sql, n: (extra[7:] if n > 1 else b"") + noisy(sql, n)
    (out, code, _), s = once(d, *ALL, answer=whole); check("what comes unasked", (out, code) == (WANT, 0), out)
    (out, code, _), s = once(d, *ALL, answer=whole, slices=True); check("the same byte by byte", (out, code) == (WANT, 0), out)
    def dies(s):
        s.put(auth(0) + READY); s.message(); s.put(problem("57P01", "shutting down")); raise Gone
    (out, code, _), s = once(d, q("select"), login=dies); check("why it went away", code == 5 and "57P01" in out, out)
    def endless(s):
        s.put(auth(0) + READY); s.message()
        for _ in range(400): s.put(msg("N", b"Sx\0\0")); time.sleep(.01)
    (out, code, t), s = once(d, q("select"), login=endless, seconds=1); check("never pauses, never answers", code == 5 and "in time" in out and t < 3, (out, t))
    # A flood never pauses at all: the wait is never over, so the time itself must be looked at.
    def flood(s):
        s.put(auth(0) + READY); s.message(); b = msg("N", b"Sx\0\0") * 50
        end = time.time() + 6
        while time.time() < end: s.put(b)
    (out, code, t), s = once(d, q("select"), login=flood, seconds=1); check("a flood", code == 5 and t < 4, (out, t))

    # LISTEN: what others say must be heard once and in its order, wherever it stands and however it is cut.
    MARK, BACK, OFF = "SAVEPOINT tsunagi_mark", "ROLLBACK TO SAVEPOINT tsunagi_mark", "RELEASE SAVEPOINT tsunagi_mark"
    # The log: with `debug` it has all that the server was asked, in that order, and the values. Over TLS the name is the same. What is sent at once is one line, with `; ` between.
    ok, out = build.build(d, "logs", open(os.path.dirname(os.path.abspath(__file__)) + "/postgres/Log.lean").read(), HEAD.replace("import Tsunagi ", "import Tsunagi public import Tsunagi.Log ")); check("the program with a log", ok, out)
    def logs(conf):
        s = Server(PORT, login=Server.scram, answer=lambda sql, n: good(sql))
        with tempfile.TemporaryDirectory() as w:
            open(w + "/.log.conf", "w").write("format = json\n" + conf)
            r = subprocess.run([f"{d}/logs"], cwd=w, env={**({"TRUST": trust["pem"], **build.names("127.0.0.1:1")} if TLS else {}), "PASSWORD": PASSWORD, "DATABASE": f"127.0.0.1:{PORT}"}, capture_output=True, text=True, timeout=30)
        s.end(); return r, [json.loads(l) for l in r.stdout.splitlines()], [a for a, _ in s.asked]
    r, lines, asked = logs("level postgres = debug\n"); said = [l["sql"] for l in lines]
    # `asked` has only the last of several that come before one `Sync`.
    LINES = ["select " + ", ".join(f"${i}" for i in range(1, 10)), "BEGIN; in $1 \n1", MARK, "in2", OFF, MARK, "bad", BACK, OFF, "in3", "COMMIT", "BEGIN; in4", "ROLLBACK", "BEGIN; in5", "bad", "ROLLBACK", 'LISTEN "a"; LISTEN "B""c"', "select 1"]
    check("all that is asked is in the log", r.returncode == 0 and said == LINES and all(l["level"] == "debug" and l["name"] == "postgres.asks" for l in lines), (r, said))
    check("and nothing else was asked", [x for l in LINES[:-2] for x in l.split("; ")] + ['LISTEN "B""c"', "select 1"] == asked, asked)
    values = [l["values"] for l in lines if "values" in l]
    check("the values are in the log", values == [['a "b"\n日本', 5, -5, True, None, "\\x00ff", ["x", None], "y" * 10000, "z" * 10000 + "... (10001 bytes)"], ["Ann"]] and lines[1]["values"] == ["Ann"], values)
    check("but not the password", PASSWORD not in r.stdout, r.stdout)
    r, lines, again = logs(""); check("without debug it is not", r.returncode == 0 and r.stdout == "" and again == asked, r)
    ok, out = build.build(d, "listen", open(os.path.dirname(os.path.abspath(__file__)) + "/postgres/Listen.lean").read(), HEAD); check("the program that listens", ok, out)
    def leaves(s): s.s.shutdown(socket.SHUT_RDWR)
    def say_(text, channel=b"a", pid=b"1234"): return msg("A", pid + channel + b"\0" + text + b"\0")
    def hears(script, *channels, rounds=2, seconds=1, answer=None, pool=False):
        """`script` goes on after LISTEN was answered. Then the server answers whatever it is asked."""
        s = Server(PORT)
        def talk(sql, k):
            if not sql.startswith("LISTEN"): return NONE + done("SELECT 1")
            s.t2 = threading.Thread(target=lambda: (time.sleep(.2), script and script(s)), daemon=True); s.t2.start(); return NONE + done("LISTEN")
        s.answer = answer or talk; t = time.time()
        r = subprocess.run([f"{d}/listen", *(channels or ["a"])], env={**({"TRUST": trust["pem"], **build.names("127.0.0.1:1")} if TLS else {}), **({"POOL": "1"} if pool else {}), "SECONDS": str(seconds), "ROUNDS": str(rounds), "PASSWORD": "", "DATABASE": f"127.0.0.1:{PORT}"}, capture_output=True, text=True, timeout=30)
        s.end(); return r.stdout + r.stderr, s, time.time() - t
    out, s, t = hears(lambda s: s.put(say_(b"one") + say_("ü|日本".encode(), b"b") + say_(b""))); check("three at once", out == "listening\na|one\nb|ü|日本\na|\n= 3\nnone\nthere\ndone\n", out)
    check("it says goodbye", s.got.endswith(b"X\0\0\0\4"), s.got[-20:]); out, s, t = hears(lambda s: s.put(say_(b"x")), rounds=1); check("at once", t < .9 and "a|x\n= 1\ndone" in out, (out, t))
    if not TLS: out, s, t = hears(lambda s: s.put(say_(b"x")), rounds=1, pool=True); check("with what the pool knows", "listening\na|x\n" in out, out)
    out, s, t = hears(lambda s: s.put(msg("N", b"Sx\0\0") + say_(b"x" * 7999) + msg("S", b"a\0b\0") + say_(b"2")), rounds=1); check("a long one, and other things between", "a|7999\na|2\n= 2\n" in out, out)
    many = b"".join(say_(b"%d" % i) for i in range(20000)); out, s, t = hears(lambda s: (s.put(many), time.sleep(.5), leaves(s)), rounds=9999); l = [x[2:] for x in out.splitlines() if x.startswith("a|")]; check("20000 in their order", l == [str(i) for i in range(20000)], (len(l), out[-100:]))
    def pieces(s):
        b = say_(b"one") + say_(b"two")
        with s.one:
            for i in range(len(b)): s.s.sendall(b[i:i + 1]); time.sleep(.002)
    out, s, t = hears(pieces, rounds=3); check("byte by byte", [x for x in out.splitlines() if x.startswith("a|")] == ["a|one", "a|two"], out)
    # Before the end of the answer to LISTEN, and in the middle of the sign of life.
    def between(sql, k):
        b = NONE + done("LISTEN" if k == 1 else "SELECT 1"); l = [say_(b"%d.%d" % (k, i)) for i in range(4)]; whole = l[0] + b[:5] + l[1] + b[5:-6] + l[2] + b[-6:] + l[3]
        return whole[:-2] if k == 1 else (l[3][-2:] if k == 2 else b"") + whole  # the end of the first comes with the second
    out, s, t = hears(None, answer=between, rounds=3); check("in the middle of answers", out == "listening\na|1.0\na|1.1\na|1.2\n= 3\nnone\nthere\na|1.3\na|2.0\na|2.1\na|2.2\na|2.3\n= 5\ndone\n", out)
    out, s, t = hears(None, "Ab", 'x"; drop table t --', "日本", rounds=0); check("names are names", [p for p in s.got.split(b"\0") if p.startswith(b"LISTEN")] == [b'LISTEN "Ab"', b'LISTEN "x""; drop table t --"', 'LISTEN "日本"'.encode()] and s.got.count(b"S\0\0\0\4") == 1, s.got)
    for n, l in [("no name", [""]), ("a long name", ["é" * 32]), ("one of two", ["a", "x" * 64])]:
        out, s, t = hears(None, *l); check("refused, and the connection is still good: " + n, out.startswith("refused  a channel has 1 to 63 bytes") and "still there" in out and b"LISTEN" not in s.got, out)
    out, s, t = hears(None, answer=lambda sql, k: problem("42501", "no") + msg("Z", b"I") if k == 1 else good(sql)); check("refused by the server", out == "refused 42501 no\nstill there\n", out)
    for n, b, words in [("an odd one", msg("A", b"12"), "no sense"), ("without its end", msg("A", b"1234a\0b"), "no sense"), ("with more behind", msg("A", b"1234a\0b\0c"), "no sense"), ("no UTF-8", say_(b"\xff"), "no sense"), ("a row", row(b"1"), "does not speak"), ("nonsense", b"HTTP/1.1 400 Bad", "does not speak"), ("a very long one", b"A\x7f\xff\xff\xff", "does not speak"), ("why it goes", problem("57P01", "going away"), "57P01")]:
        out, s, t = hears(lambda s: s.put(b)); check("lost: " + n, words in out and "lost" in out and "a|" not in out and t < 1.5, (out, t))
    out, s, t = hears(leaves, seconds=5); check("it breaks, and that is seen at once", "lost" in out and t < 2, (out, t))
    out, s, t = hears(None, answer=lambda sql, k: NONE + done("LISTEN") if k == 1 else b""); check("it is silent, and that is seen when it is asked", "none\nlost the server has not answered in time" in out and t < 4, (out, t))

    # The pool: a database that takes many connections, and a program with many clients that may have 3 of them.
    ok, out = build.build(d, "pool", open(os.path.dirname(os.path.abspath(__file__)) + "/postgres/Pool.lean").read(), HEAD); check("the program with a pool", ok, out)
    class Many:
        """Each connection has a thread. `answer(connection, sql)` gives bytes, or None to break off."""
        def __init__(self, port): self.l = socket.create_server(("127.0.0.1", port), backlog=200); self.all = []; self.hellos = []; self.now = self.most = 0; self.lock = threading.Lock(); self.answer = lambda c, sql: good(sql); self.t = threading.Thread(target=self.run, daemon=True); self.t.start()
        def run(self):
            while True:
                try: c, _ = self.l.accept()
                except OSError: return
                threading.Thread(target=self.one, args=(c,), daemon=True).start()
        def one(self, c):
            with self.lock: self.now += 1; self.most = max(self.most, self.now)
            f = None
            try:
                c = safe(c); self.all.append(c); f = c.makefile("rb"); self.hellos.append(f.read(struct.unpack("!I", f.read(4))[0] - 4)); c.sendall(auth(0) + READY)
                while k := f.read(1):
                    b = f.read(struct.unpack("!I", f.read(4))[0] - 4)
                    if k == b"P": sql = b.split(b"\0")[1].decode()
                    if k == b"S":
                        a = self.answer(c, sql)
                        if a is None: break
                        c.sendall(a)
            except (OSError, struct.error, ValueError): pass
            with self.lock: self.now -= 1
            hang(c)
        def stop(self): hang(self.l); self.l.close(); self.t.join(5); self.close_idle()
        def close_idle(self, words=b""):
            for c in self.all:
                try: c.sendall(words) if words else None; hang(c)
                except OSError: pass
            time.sleep(.1)
    def hang(c):
        try: c.shutdown(socket.SHUT_RDWR)
        except OSError: pass
    base = Many(PORT); p = subprocess.Popen([f"{d}/pool"], env={**({"TRUST": trust["pem"]} if TLS else {}), "DATABASE": f"127.0.0.1:{PORT}", "PORT": str(PORT + 1)})
    def say(x):
        with socket.create_connection(("127.0.0.1", PORT + 1), 20) as s:
            s.sendall(x.encode()); back = b""
            while y := s.recv(4096): back += y
            return back.decode()
    try:
        for _ in range(200):
            try: socket.create_connection(("127.0.0.1", PORT + 1)).close(); break
            except OSError: time.sleep(.01)
        check("one after the other", [say(x) for x in "qtbrqq"] == ["rows SELECT 2", "kept ", "refused 23505", "given up ", "rows SELECT 2", "rows SELECT 2"]); check("all on one connection", len(base.all) == 1, len(base.all))
        if TLS:
            # Linux shows its timers: 02 is the one that asks a silent side. The connection lies in the pool now.
            time.sleep(.3); l = [x.split() for x in open("/proc/net/tcp")]; l = [x[5] for x in l if x[2] == f"0100007F:{PORT:04X}" and x[3] == "01"]
            check("Linux asks whether a silent server is still there", len(l) == 1 and l[0].startswith("02:") and 5000 < int(l[0][3:], 16) <= 6100, l)
        with concurrent.futures.ThreadPoolExecutor(60) as many:
            base.answer = lambda c, sql: time.sleep(.01) or good(sql)
            l = list(many.map(say, "qtbr" * 30)); check("120 at once", all(x.split()[0] in ("rows", "kept", "refused", "given") for x in l), l); check("never more than 3 connections", base.most == 3, base.most)
            base.answer = lambda c, sql: time.sleep(1.2) or good(sql); t = time.time(); l = list(many.map(say, "q" * 9)); t = time.time() - t
            check("who waits too long is told that nothing was done", l.count("rows SELECT 2") >= 3 and any("in use" in x for x in l) and all(x.startswith("rows") or "in use" in x or "in time" in x for x in l) and t < 6, (l, t))
        # Three at a time, as they came. The pause is so long that they come in this order.
        base.answer = lambda c, sql: time.sleep(.5) or good(sql); order = []
        def nth(i): time.sleep(.05 * i); x = say("q"); order.append(i); return x
        with concurrent.futures.ThreadPoolExecutor(9) as many: l = list(many.map(nth, range(9)))
        check("who came first is served first", [sorted(order[i:i + 3]) for i in (0, 3, 6)] == [[0, 1, 2], [3, 4, 5], [6, 7, 8]] and all(x == "rows SELECT 2" for x in l), (order, l))
        base.answer = lambda c, sql: None
        l = [say("q") for _ in range(8)]; check("broken off 8 times", all(x.startswith("lost") for x in l), l)
        l = [say("t") for _ in range(8)]; check("nothing was begun 8 times", all(x.startswith("none") for x in l), l)
        for sql, want in [("in", "lost"), ("COMMIT", "unknown")]:
            base.answer = lambda c, x: None if x == sql else good(x); l = [say("t") for _ in range(5)]; check(f"broken off at {sql}", all(x.startswith(want) for x in l), l)
        base.answer = lambda c, x: None if x == "ROLLBACK" else good(x); l = [say(x) for x in "brbrbr"]; check("broken off at the end of what is not kept", l == ["refused 23505", "given up "] * 3, l)
        base.answer = lambda c, x: problem("23505", "late") + msg("Z", b"I") if x == "COMMIT" else good(x); l = [say("t") for _ in range(5)]; check("COMMIT is refused 5 times", l == ["refused 23505"] * 5, l)
        check("every connection begins with the settings", len(base.hellos) > 20 and all(h.endswith(b"\0TimeZone\0UTC\0statement_timeout\0005000\0application_name\0pool\0\0") for h in base.hellos), base.hellos[-1])
        # Would one be forgotten each time, then there would be none left by now.
        base.answer = lambda c, sql: time.sleep(.02) or good(sql); base.most = base.now
        with concurrent.futures.ThreadPoolExecutor(30) as many: l = list(many.map(say, "q" * 60)); check("none was forgotten", all(x == "rows SELECT 2" for x in l) and base.most == 3, (l, base.most))
        # Three have the connections until just when the time of the others is over, who came in the same few milliseconds. So many are called in the moment in which they give up.
        with concurrent.futures.ThreadPoolExecutor(60) as many:
            got = []
            for turn in range(8):
                base.answer = lambda c, sql: good(sql); until = time.time() + 1.02 + .002 * turn
                base.answer = lambda c, sql: time.sleep(max(0, until - time.time())) or good(sql); first = [many.submit(say, "q") for _ in range(3)]; time.sleep(.02)
                got += many.map(say, "s" * 57); [f.result() for f in first]
            n = sum(x.startswith("rows") for x in got); check("called just when they give up", 20 < n < len(got) - 20 and all(x.startswith("rows") or "in use" in x for x in got), (n, len(got), set(got)))
            base.answer = lambda c, sql: time.sleep(.05) or good(sql); base.most = base.now; t = time.time(); l = list(many.map(say, "q" * 30)); t = time.time() - t
            check("and no connection is lost by that", all(x == "rows SELECT 2" for x in l) and base.most == 3 and t < 1, (l, base.most, t))
            # The connections break while others wait. Who waits makes new ones in their place.
            old = set(base.all); base.answer = lambda c, sql: time.sleep(.3) if c in old else good(sql); t = time.time(); l = list(many.map(say, "q" * 12)); t = time.time() - t
            check("three break while nine wait", sorted(x.split()[0] for x in l) == ["lost"] * 3 + ["rows"] * 9 and t < 1.5, (l, t))
            # Nor can new ones be made. Then all hear why, and nobody waits until their time is over.
            base.answer = lambda c, sql: time.sleep(.6); f = [many.submit(say, "q") for _ in range(12)]; time.sleep(.3); hang(base.l); base.l.close(); t = time.time(); l = [x.result() for x in f]; t = time.time() - t
            check("three break while nine wait, and the database is gone", sorted(x.split()[0] for x in l) == ["lost"] * 3 + ["none"] * 9 and not any("in use" in x for x in l) and t < 1, (l, t))
            base.stop(); base = Many(PORT)
        base.answer = lambda c, sql: good(sql)
        for n, words in [("closed while idle", b""), ("thrown out while idle", problem("57P01", "going away"))]:
            base.close_idle(words); l = [say(x) for x in "qtq"]; check(n + ": nobody notices", l == ["rows SELECT 2", "kept ", "rows SELECT 2"], l)
        n = len(base.all); base.all[-1].sendall(msg("N", b"Shello\0\0") + msg("S", b"a\0b\0")); time.sleep(.05); l = [say(x) for x in "qq"]; check("something was said while idle", l == ["rows SELECT 2"] * 2 and len(base.all) == n, l)
        base.all[-1].sendall(problem("57P01", "going away")); time.sleep(.05); l = [say(x) for x in "qq"]; check("it says that it goes, and has not gone yet", l == ["rows SELECT 2"] * 2 and len(base.all) == n + 1, (l, len(base.all) - n))
        # It breaks just when it is used again. For `begin` another one is taken, since nothing was asked yet.
        old = set(base.all); base.answer = lambda c, sql: None if c in old else good(sql); check("broken at `begin`", say("t") == "kept ")
        base.stop(); l = [say("q"), say("t")]; check("the database is gone", all(x.startswith("none") for x in l), l)
        base = Many(PORT); check("and there again", [say("q"), say("t")] == ["rows SELECT 2", "kept "])
    finally: base.stop(); p.kill(); p.wait()

    # Broken off after every single byte. What `commit` says must be true.
    STEPS = ["begin", q("in"), "commit"]
    (out, code, _), s = once(d, *STEPS); start, a, b, end = s.marks; assert code == 0, out
    def one(k, cut):
        (out, code, _), s = once(d, *STEPS, port=PORT + 1 + k, cut=cut)
        if cut >= end: return "kept" in out and code == 0
        if cut >= b: return "unknown" in out and "kept" not in out and code == 5
        if cut >= start: return "lost" in out and "kept" not in out and "unknown" not in out and code == 5
        return code == 4 and "begun" not in out
    def lane(k): return [c for c in range(k, end + 1, 3) if not one(k, c)]
    with concurrent.futures.ThreadPoolExecutor(3) as pool: wrong = sum(pool.map(lane, range(3)), [])
    check(f"broken off at {end + 1} places", not wrong, wrong)
    # One bit is changed in what the server says about the password. The rest of the server goes on as if nothing were wrong.
    _, s = once(d, login=Server.scram)
    spare = len(auth(0) + READY); last = s.marks[0] - spare
    def lane(k):
        bad = []
        for c in range(k, last, 3):
            (out, code, t), s = once(d, "begin", port=PORT + 1 + k, login=Server.scram, change=c, seconds=1)
            # In the first message, the list of ways may be changed where it does not matter to us.
            if code == 0 and c >= 43 or t > 4 or "hangs" in out: bad.append((c, out))
        return bad
    with concurrent.futures.ThreadPoolExecutor(3) as pool: wrong = sum(pool.map(lane, range(3)), [])
    check(f"changed at {last} places", last > 150 and not wrong, wrong)
    # Plans: what the server is asked, and what is said if it breaks off anywhere.
    ok, out = build.build(d, "db", open(os.path.dirname(os.path.abspath(__file__)) + "/postgres/Db.lean").read(), HEAD); check("the program with plans", ok, out)
    def plan(*steps, pool=False, **how):
        s = Server(PORT, **how); e = {**({"TRUST": trust["pem"]} if TLS else {}), **({"POOL": "1"} if pool else {}), "PASSWORD": "", "DATABASE": f"127.0.0.1:{PORT}"}
        r = subprocess.run([f"{d}/db", *steps], env=e, capture_output=True, text=True, timeout=30); s.end(); return r.stdout + r.stderr, s
    LONG = "ask in1 ?bad in2 ?in3"
    ASKED = ["BEGIN", "in1", MARK, "bad", BACK, OFF, "in2", MARK, "in3", OFF, "COMMIT"]
    for pool in (False, True):
        n = " of the pool" if pool else ""
        out, s = plan(LONG, pool=pool); marks = s.marks; check("a plan" + n, out == "done [23505] 3\n" and [a for a, _ in s.asked] == ASKED, (out, s.asked))
        out, s = plan("ask in1 bad in2", "ask in1 !", "ask", LONG, pool=pool); check("plans one after the other" + n, out == "refused 23505\nfailed given up\ndone [] 0\ndone [23505] 3\n" and [a for a, _ in s.asked] == ["BEGIN", "in1", "bad", "ROLLBACK", "BEGIN", "in1", "ROLLBACK", *ASKED], (out, s.asked))
        out, s = plan("ask in1 ~ in2 ?in3", "ask ~ in1", "ask ?in1 ~", "ask ~", pool=pool); check("nothing is kept" + n, out == "done [] 3\ndone [] 1\ndone [] 1\ndone [] 0\n" and [a for a, _ in s.asked] == ["BEGIN", "in1", "in2", MARK, "in3", OFF, "ROLLBACK", "BEGIN", "in1", "ROLLBACK", "BEGIN", MARK, "in1", OFF, "ROLLBACK"], (out, s.asked))
        out, s = plan("ask zero", "ask in1 zero", "ask in2", pool=pool); check("a question that cannot be sent" + n, out == "refused \nrefused \ndone [] 1\n" and [a for a, _ in s.asked] == ["ROLLBACK", "BEGIN", "in1", "ROLLBACK", "BEGIN", "in2", "COMMIT"], (out, s.asked))
        # The first question must be there already when the server sees BEGIN.
        behind = []; s = Server(PORT); s.answer = lambda sql, n: (behind.append(bool(TLS and s.s.pending()) or bool(select.select([s.s], [], [], .5)[0])) if sql == "BEGIN" else None) or good(sql)
        r = subprocess.run([f"{d}/db", "ask in1 in2"], env={**({"TRUST": trust["pem"]} if TLS else {}), **({"POOL": "1"} if pool else {}), "PASSWORD": "", "DATABASE": f"127.0.0.1:{PORT}"}, capture_output=True, text=True, timeout=30); s.end(); check("BEGIN takes no time of its own" + n, r.stdout == "done [] 2\n" and behind == [True], (r, behind))
        got = [plan(LONG, pool=pool, cut=m + 3)[0].split(" ")[0] for m in marks[:-1]]; check("a plan breaks off anywhere" + n, len(got) == 11 and got == ["none" if pool else "lost"] + ["lost"] * 9 + ["unknown"], got)
        liar = lambda bad: lambda sql, n: (problem("XX000", "no") + msg("Z", b"E")) if sql == bad else (NONE + done("ROLLBACK")) if bad == "" and sql == "COMMIT" else good(sql)
        got = [plan(LONG, pool=pool, answer=liar(x))[0].split(" ")[0].strip() for x in (MARK, BACK, OFF, "")]; check("marks and the end are refused" + n, got == ["lost", "lost", "lost", "refused"], got)

    # The pool has one connection. If it breaks anywhere and is not counted as gone, the next plan gets none.
    for sql, step, want in [("BEGIN", "ask in1", "none"), ("BEGIN", "ask ?in1", "none"), ("ROLLBACK", "ask bad", "refused"), ("ROLLBACK", "ask in1 ~", "done"), ("in1", "ask in1", "lost"), (MARK, "ask ?in1", "lost"), (OFF, "ask ?in1", "lost"), (BACK, "ask ?bad", "lost"), ("bad", "ask ?bad", "lost"), ("COMMIT", "ask in1", "unknown"), ("ROLLBACK", "ask in1 bad", "refused"), ("ROLLBACK", "ask in1 !", "failed")]:
        many_ = Many(PORT); left = [1]; many_.answer = lambda c, x: None if x == sql and left and left.pop() else good(x)
        r = subprocess.run([f"{d}/db", step, "ask in2"], env={**({"TRUST": trust["pem"]} if TLS else {}), "POOL": "1", "PASSWORD": "", "DATABASE": f"127.0.0.1:{PORT}"}, capture_output=True, text=True, timeout=30).stdout.splitlines(); many_.stop()
        check(f"broken off at {sql} in `{step}`, and then the next plan", len(r) == 2 and r[0].startswith(want) and r[1] == "done [] 1", r)

    # A connection that was used before breaks when it is used again: at BEGIN another one is taken, and after that not, or a question could be asked twice.
    for sql, want in [("BEGIN", "done"), ("in1", "lost")]:
        many_ = Many(PORT); seen = []; many_.answer = lambda c, x: (seen.append(x), None if x == sql and seen.count(x) == 2 else good(x))[1]
        r = subprocess.run([f"{d}/db", "ask in1", "ask in1", "ask in2"], env={**({"TRUST": trust["pem"]} if TLS else {}), "POOL": "1", "PASSWORD": "", "DATABASE": f"127.0.0.1:{PORT}"}, capture_output=True, text=True, timeout=30).stdout.splitlines(); many_.stop()
        check(f"used before, and broken off at {sql}", [x.split(" ")[0] for x in r] == ["done", want, "done"] and seen.count("in1") == 2, (r, seen))

    if TLS:
        # What comes before TLS is not hidden, so anybody could have written it.
        def door(says, then=None):
            """A server that is asked for TLS, and says something else. Gives what the program said, and what it sent."""
            l = socket.create_server(("127.0.0.1", PORT)); got = []
            def run():
                c, _ = l.accept(); c.settimeout(3); b = c.recv(100); got.append(b)
                try:
                    if says: c.sendall(says)
                    if then: then(c)
                    while b := c.recv(65536): got.append(b)
                except OSError: pass
                c.close()
            t = threading.Thread(target=run, daemon=True); t.start(); r = ask(d, PORT, q("select"), seconds=1); t.join(8); l.close(); return r, b"".join(got)
        for n, says, words in [("the server does not do TLS", b"N", "does not do TLS"), ("an error in place of TLS", problem("0A000", "forged"), "does not speak"), ("nonsense", b"x", "does not speak"), ("ready, without TLS", auth(0) + READY, "does not speak"),
                               ("silent", b"", "in time"), ("silent in the agreement", b"S", "too long"), ("something is put in before TLS", b"S" + auth(0) + READY, "TLS does not work"), ("N, and then as if nothing were", b"N" + auth(0) + READY, "does not do TLS")]:
            (out, code, t), got = door(says); check(n, code == 4 and words in out and got.startswith(ASKS) and b"postgres" not in got and t < 5, (out, code, t, got))
        certificate(d, "other"); certificate(d, "name", "ca", "DNS:db.example.com"); certificate(d, "forged", "other"); certificate(d, "alone")
        for n, name, words in [("a certificate for another name", "name", "another name"), ("a certificate from somebody else", "forged", "nobody that we trust"), ("a certificate from nobody", "alone", "nobody that we trust")]:
            c = shows(d, name); seen = []
            def then(s):
                try: s = c.wrap_socket(s, server_side=True); seen.append(s.recv(100))
                except OSError: pass
            (out, code, t), _ = door(b"S", then); check(n, code == 4 and words in out and not any(seen), (out, code, seen))
        c = shows(d, "leaf"); c.maximum_version = ssl.TLSVersion.TLSv1_2; good_ = trust["context"]; trust["context"] = c; (out, code, _), s = once(d, *ALL, login=Server.scram); check("TLS 1.2", (out, code) == (WANT, 0), out); trust["context"] = good_
        r = subprocess.run([f"{d}/ask", q("select")], env={"TRUST": trust["pem"], **build.names("127.0.0.1:1"), "SECONDS": "1", "PASSWORD": "", "DATABASE": "name.invalid:5432"}, capture_output=True, text=True, timeout=20); check("a name that nobody knows", r.returncode == 4 and "no answer" in r.stderr, r)
print("pass" if not failed else f"{failed} failed"); sys.exit(failed > 0)

#!/usr/bin/env python3
"""typedjson.py: `tsu json`. What is written is what Python reads, what is wrong is said with its place, and the types for TypeScript. That what was written is read as the same is proved for each type."""
import json, os, subprocess, sys, tempfile, build
failed = 0
def check(n, ok, got=""):
    global failed; failed += not ok; print("ok  " if ok else "FAIL", n, "" if ok else str(got)[:1500], flush=True)
HEAD = "module\npublic import Tsunagi public import Tsunagi.Json\n@[expose] public section\nopen Tsunagi\n"
MANY = 40
TYPES = f"""namespace shop
inductive Side | buy | sell
  deriving BEq
tsu json Side with buy as "BUY"
inductive Access | read | write | json
tsu json Access
structure Base where
  id : Nat
  note : Option String
structure Item where
  price : Decimal
  side : Side
  change : Int := 3
tsu json Item with price as "the price"
structure Order extends Base where
  items : List Item
  more : Option (List (Option Nat))
  yes : Bool
  any : json.Value
  access : Access
/-- An order. -/
tsu json Order as "AdminOrder" with id as "orderId", yes as "a\\"</b"
structure Loose where
  a : Option json.Value
tsu json Loose
structure Many where
{"".join(f"  field{i} : Nat{chr(10)}" for i in range(MANY))}
tsu json Many
namespace other
inductive Side | left | right
tsu json Side
structure Both where
  a : shop.Side
  b : Side
tsu json Both
end other
end shop
example (o : shop.Order) : shop.Order.read o.json = .ok o := json.Same.read_write [] o
example : json.Same shop.Many := inferInstance
"""
PROGRAM = TYPES + """def order : shop.Order := { id := 7, note := none, items := [⟨12.50, .buy, -2⟩, ⟨1e3, .sell, 0⟩], more := some [some 1, none], yes := true, any := .object [("x", .null)], access := .read }
def said (l : List String) : String := "\\n".intercalate l
/-- What it is after it was read, written again. -/
def again (s : String) : String := match json.read s with
  | none => "no JSON"
  | some j => match shop.Order.read j with | .ok o => o.json.line | .error l => said l
def types (r : Except String String) : String := match r with | .ok s => s | .error e => "error: " ++ e
tsu function answer (arguments : texts) -> ok (text : text) := ok (match arguments with
  | ["order"] => order.json.line
  | ["read", s] => again s
  | ["loose", s] => match json.read s with | some j => (match shop.Loose.read j with | .ok a => a.json.line | .error l => said l) | none => "no JSON"
  | ["types"] => types shop.Order.typescript
  | ["all"] => types (json.typescript [json.Shape.ty shop.Loose, json.Shape.ty shop.Item, json.Shape.ty (List shop.Order)])
  | ["both"] => types shop.other.Both.typescript
  | _ => "what?")
tsu main
  arguments
    | err => exit status=1
  answer
  write text=text
    | ok => exit status=0
    | err => exit status=1
"""
with tempfile.TemporaryDirectory() as d:
    ok, out = build.build(d, "p", PROGRAM, HEAD); check("the program", ok and "warning" not in out, out[-1500:])
    if not ok: sys.exit(1)
    def ask(*l): r = subprocess.run([d + "/p", *l], capture_output=True, text=True, timeout=20); return r.stdout + r.stderr
    line = ask("order"); j = json.loads(line)
    want = {"orderId": 7, "note": None, "items": [{"the price": "12.50", "side": "BUY", "change": -2}, {"the price": "1000", "side": "sell", "change": 0}], "more": [1, None], 'a"</b': True, "any": {"x": None}, "access": "read"}
    check("written", j == want and list(j) == list(want), line); check("and read again", ask("read", line) == line)
    def but(**more): return json.dumps({k: v for k, v in {**want, **more}.items() if v is not ...})
    check("what may be missing, and what nobody knows", json.loads(ask("read", but(note=..., more=..., new=[1]))) == {**want, "more": None})
    check("a price as a number, and with an exponent", [json.loads(ask("read", but(items=[{"the price": p, "side": "BUY", "change": 0}])))["items"][0]["the price"] for p in (12.5, 3, "1.5E+10")] == ["12.5", "3", "15000000000"])
    for n, text, words in [
        ("all mistakes at once, with their places", but(orderId=-1, note=5, items=[want["items"][0], {"the price": "x", "side": "buy"}, 3], more=[1, "2"], access=None),
            ["orderId must be a whole number, and not less than 0", "note must be a text", 'items[1].the price must be a number, best as a text such as "12.50"', 'items[1].side must be one of "BUY", "sell"', "items[1].change is missing", "items[2] must be an object", "more[1] must be a whole number, and not less than 0", 'access must be one of "read", "write", "json"']),
        ("something that is missing", but(orderId=..., any=...), ["orderId is missing", "any is missing"]), ("a number that is not whole", but(orderId=1.0), ["orderId must be a whole number, and not less than 0"]),
        ("no object", "[]", ["the value must be an object"]), ("no list", but(items={}), ["items must be a list"]), ("not true and not false", but(**{'a"</b': 1}), ['a"</b must be true or false'])]:
        got = ask("read", text); check(n, got.split("\n") == words, got)
    got = ask("read", but(items=[1] * 1000)).split("\n"); check("of a long list only the first mistakes", got == [f"items[{i}] must be an object" for i in range(20)], (len(got), got[-1]))
    check("any JSON, which may be missing", (ask("loose", '{"a":[1]}'), ask("loose", "{}")) == ('{"a":[1]}', '{"a":null}'))
    side, item = 'export type Side = "BUY" | "sell";\n', 'export type Item = { "the price": string; side: Side; change: number };\n'
    orders = 'export type Access = "read" | "write" | "json";\nexport type AdminOrder = { orderId: number; note: string | null; items: Item[]; more: (number | null)[] | null; "a\\u0022\\u003c/b": boolean; any: unknown; access: Access };\n'
    check("TypeScript", ask("types") == side + item + orders, ask("types")); check("each type once", ask("all") == "export type Loose = { a: unknown | null };\n" + side + item + orders, ask("all"))
    check("two types with one name", "two types are called Side" in ask("both"), ask("both"))
    ok, out = build.check(d, "loose", TYPES + "example : json.Same shop.Loose := inferInstance\n", HEAD); check("nobody can say whether a `null` was there", not ok and "Same shop.Loose" in out, out[-500:])
print("pass" if not failed else f"{failed} failed"); sys.exit(failed > 0)

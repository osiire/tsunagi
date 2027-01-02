"""smalltest.py EXT.TXT OUT.LEAN: each function of Lean that takes and gives only numbers of a fixed size, with all pairs of numbers at the edges. `rand.sh small` compares."""
import re, sys
T = {"uint8_t", "uint16_t", "uint32_t", "uint64_t", "size_t", "double", "float"}
print_ = []
for l in open(sys.argv[1]):
    p, c, r, a, m, n = l.rstrip("\n").split("\t"); a = [x for x in a.strip("[]").split(", ") if x]
    if r in T and a and set(a) <= T and re.match(r"(U?Int\d+|[UI]Size|Bool|Float|Float32)\.", n) and not re.search(r"[dD]ec|Model|\.l[te]$|_|ofNatLT", n): print_.append((n, len(a)))
    elif re.fullmatch(r"(Int\d+|ISize)\.(toInt|ofInt|ofNat)|(Float|Float32)\.(toString|scaleB|frExp)|Nat.trailingZeros|U(Int\d+|Size)\.(toBitVec)", n): print_.append((n, len(a)))
ints = [0, 1, 2, 3, 7, 8, 63, 127, 128, 200, 255, 256, 32767, 32768, 65535, 65536, 2**31 - 1, 2**31, 2**32 - 1, 2**32, 2**62, 2**63 - 1, 2**63, 2**64 - 1, 2**64, 2**70 + 5]
out = """namespace Rand
class Pick (α : Type) where
  all : List α
class Say (α : Type) where
  say : α → String
def ints : List Int := [%s]
instance : Pick Nat := ⟨ints.map (·.toNat)⟩
instance : Pick Int := ⟨ints ++ ints.map (- ·)⟩
instance : Say Nat := ⟨toString⟩
instance : Say Int := ⟨toString⟩
instance : Say String := ⟨id⟩
instance : Say Bool := ⟨toString⟩
instance : Pick Bool := ⟨[false, true]⟩
instance {n : Nat} : Say (BitVec n) := ⟨fun x => toString x.toNat⟩
def fs : List Float := [0.0, -0.0, 1.0, -1.0, 0.5, -2.5, 1.5, 3.7, 127.9, 128.0, -129.0, 255.5, 256.0, 65535.9, -40000.25, 2147483648.0, -2147483649.0, 4294967296.5, 9.3e18, -9.3e18, 1.9e19, 1e300, 1e-310, 0.1, 1.0 / 0.0, -1.0 / 0.0, 0.0 / 0.0]
instance : Pick Float := ⟨fs⟩
instance : Pick Float32 := ⟨fs.map (·.toFloat32)⟩
instance : Say Float := ⟨fun x => toString x.toBits⟩
instance : Say Float32 := ⟨fun x => toString x.toBits⟩
instance {α β : Type} [Say α] [Say β] : Say (α × β) := ⟨fun x => Say.say x.1 ++ "," ++ Say.say x.2⟩
""" % ", ".join(map(str, ints))
for t in ["8", "16", "32", "64"]: out += f"instance : Pick UInt{t} := ⟨(ints.map fun i => UInt{t}.ofNat i.toNat).eraseDups⟩\ninstance : Say UInt{t} := ⟨toString⟩\ninstance : Pick Int{t} := ⟨(ints.map fun i => Int{t}.ofInt (if i % 3 == 0 then -i else i)).eraseDups⟩\ninstance : Say Int{t} := ⟨toString⟩\n"
for t in "UI": out += f"instance : Pick {t}Size := ⟨(ints.map fun i => {t}Size.ofNat i.toNat).eraseDups⟩\ninstance : Say {t}Size := ⟨toString⟩\n".replace("ISize := ⟨toString", "ISize := ⟨fun x => toString x.toInt")
out += """variable {α β γ δ : Type} [Pick α] [Pick β] [Pick γ] [Say α] [Say β] [Say δ]
-- One time as it is, where the C of the function is in its place, and one time as a value.
@[inline] def one (n : String) (f : α → δ) : String := n ++ String.join ((Pick.all (α := α)).map fun a => " " ++ Say.say (f a)) ++ "\\n"
@[inline] def two (n : String) (f : α → β → δ) : String := n ++ String.join ((Pick.all (α := α)).map fun a => String.join ((Pick.all (α := β)).map fun b => " " ++ Say.say (f a b))) ++ "\\n"
@[inline] def three (n : String) (f : α → β → γ → δ) : String := n ++ String.join ((Pick.all (α := α)).map fun a => String.join ((Pick.all (α := β)).map fun b => String.join ((Pick.all (α := γ)).map fun c => " " ++ Say.say (f a b c)))) ++ "\\n"
@[noinline] def asValue (n : String) (f : α → β → δ) : String := two n f
"""
W = {1: "one", 2: "two", 3: "three"}; parts = []
for n, k in print_: parts.append(f'{W[k]} "{n}" {n}' + (f' ++ asValue "{n} as a value" {n}' if k == 2 else ""))
for t in ["UInt8", "UInt16", "UInt32", "UInt64", "USize", "Int8", "Int16", "Int32", "Int64", "ISize", "Float", "Float32"]:
    for o in ["a < b", "a ≤ b"] + ([] if "Float" in t else ["a = b"]): parts.append(f'two "{t} {o}" (fun (a b : {t}) => decide ({o}))')
size = -(-len(parts) // 12)
for i in range(12): out += f"@[noinline] def part{i} (u : Nat) : String := " + " ++\n  ".join(['""'] + parts[i * size:(i + 1) * size]) + "\n"
out += "def all : Nat → String\n" + "".join(f"  | {i} => part{i} {i}\n" for i in range(11)) + "  | n => part11 n\nend Rand\n"
open(sys.argv[2], "w").write(out); print(len(print_), "functions")

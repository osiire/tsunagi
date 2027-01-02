"""wide.py FILE: writes functions of Lean with up to 100 inputs that are handed on as values, as a long `do` block makes them: with all but one or two inputs known, in two steps, and with one input more than the function itself has."""
import sys
out = ["module\n@[expose] public section\nnamespace Rand\ndef mix (n m : Nat) : Nat := (n * 31 + m) % 1000003\n@[noinline] def one (f : Nat → Nat) (x : Nat) : Nat := f x\n@[noinline] def two (f : Nat → Nat → Nat) (x y : Nat) : Nat := f x y\n@[noinline] def part (f : Nat → Nat → Nat) (x : Nat) : Nat → Nat := f x\n@[noinline] def text (f : String → String) (s : String) : String := f s"]
looks = []
for n in (15, 16, 17, 18, 33, 51, 64, 65, 100):
    p = [f"a{i}" for i in range(n)]; known = lambda k: " ".join(f"(i + {7 * j})" for j in range(n - k))
    fold = "7"
    for a in p: fold = f"mix ({fold}) {a}"
    out.append(f"@[noinline] def w{n} ({' '.join(p)} : Nat) : Nat := {fold}")
    out.append(f"@[noinline] def t{n} ({' '.join(p)} : String) : String := String.intercalate \",\" [{', '.join(p)}]")
    # It gives a function back, so whoever calls it has one input more than it takes.
    out.append(f"@[noinline] def m{n} ({' '.join(p)} : Nat) : Nat → Nat := if a0 % 2 == 0 then mix ({fold}) else fun x => x + a{n - 1}")
    looks += [f"one (w{n} {known(1)}) i", f"two (w{n} {known(2)}) i 5", f"one (part (w{n} {known(2)}) i) 9", f"two (m{n} {known(1)}) i 4"]
    looks.append(f"text (t{n} " + " ".join(f's!"{{i}}x{j}"' for j in range(n - 1)) + ') "end"')
out.append("def all (i : Nat) : String := String.join [" + ", ".join(f's!"{{{l}}}\\n"' if "\"" not in l else f"({l}), \"\\n\"" for l in looks) + "]\nend Rand")
open(sys.argv[1], "w").write("\n".join(out) + "\n")

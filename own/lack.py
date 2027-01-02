"""What `step.sh` says of OwnLack.lean, against the lines with LACKS in it"""
import re, sys
want = {(i, n) for i, l in enumerate(open("OwnLack.lean"), 1) if (m := re.search(r"-- LACKS (.+)$", l)) for n in m.group(1).split()}
got = {(int(m.group(1)), m.group(2)) for m in re.finditer(r"^error: OwnLack.lean:(\d+): `(\S+)` of Lean", sys.stdin.read(), re.M)}
print("as it should be," if want == got else "WRONG", len(want), "lines"); print("missing", want - got, "too many", got - want) if want != got else None

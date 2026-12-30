"""Makes functions of all programs in the folder D: usage functions.py D"""
import json, re, sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); import build
d = sys.argv[1]; f = open(d + "/lakefile.toml").read(); roots = []
for name, root in re.findall(r'\[\[lean_exe\]\]\nname = "(\w+)"\nroot = "([\w.]+)"', f):
    p = d + "/" + root.replace(".", "/") + ".lean"; text = open(p).read()
    if not re.search(build.MAIN, text, re.M): print("as it is:", name); continue
    parts, main = build.functions(root, text); open(p, "w").write(parts); open(f"{d}/Fun{name}.lean", "w").write(main); roots.append(root)
    f = f.replace(f'name = "{name}"\nroot = "{root}"', f'name = "{name}"\nroot = "Fun{name}"')
open(d + "/lakefile.toml", "w").write(f + f"\n[[lean_lib]]\nname = \"parts\"\nroots = {json.dumps(roots)}\n"); print(len(roots), "programs")

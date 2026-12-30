"""Makes functions of all programs in the folder D, and of the libraries once for all of them, see `once/Once/`: usage functions.py D"""
import json, re, shutil, sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); import build
d = sys.argv[1]; f = open(d + "/lakefile.toml").read(); roots = []
for name, root in re.findall(r'\[\[lean_exe\]\]\nname = "(\w+)"\nroot = "([\w.]+)"', f):
    p = d + "/" + root.replace(".", "/") + ".lean"; text = open(p).read()
    if not re.search(build.MAIN, text, re.M): print("as it is:", name); continue
    parts, main = build.functions(root, text, "public import Once.All\n"); open(p, "w").write(parts); open(f"{d}/Fun{name}.lean", "w").write(main); roots.append(root)
    f = f.replace(f'name = "{name}"\nroot = "{root}"', f'name = "{name}"\nroot = "Fun{name}"')
once = ["Once." + f[:-5] for f in sorted(os.listdir(build.ROOT + "/tests/once/Once"))]
open(d + "/lakefile.toml", "w").write(f + f"\n[[lean_lib]]\nname = \"parts\"\nroots = {json.dumps(roots)}\n[[lean_lib]]\nname = \"Once\"\nroots = {json.dumps(once)}\n"); shutil.copytree(build.ROOT + "/tests/once/Once", d + "/Once"); print(len(roots), "programs")

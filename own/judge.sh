# judge.sh NAME FILE: only what is copied of the cells of a program, without making it
cd ~/.cache/tsunagi-ownership/spike; export PATH=$HOME/projs/tsunagi-ownership/.toolchain/lean-4.37.1-linux/bin:$PATH
mkdir -p judged; cp "$2" J$1.lean; grep -q "\"J$1\"" lakefile.toml || printf '[[lean_lib]]\nname = "J%s"\n' $1 >> lakefile.toml
lake build Steps J$1 > judged/$1.b 2>&1 || { grep -A5 error judged/$1.b | head -20; exit 1; }
printf 'import Steps\nimport J%s\n#eval Own.steps "judged/%s.c" "J%s.lean"\n' $1 $1 $1 > judged/$1.lean; lake env lean judged/$1.lean > judged/$1.out 2>&1
if grep -q 'cells are copied' judged/$1.out; then lake build Marked > judged/$1.m 2>&1 || grep -A4 error judged/$1.m | head -12
 printf 'import Steps\nimport Marked\n#eval Own.steps "" "%s" (tell := true)\n' "$(basename $1)" > judged/$1M.lean; lake env lean judged/$1M.lean 2>&1 | cut -c1-400 | head -30
else grep -vE '^p_' judged/$1.out | cut -c1-500 | head -12; fi

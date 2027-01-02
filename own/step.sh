# step.sh NAME PROG: the C of a program, and the program. If something of a cell would be copied, it says where, and there is no program.
cd ~/.cache/tsunagi-ownership/spike; W=$HOME/projs/tsunagi-ownership; export PATH=$W/.toolchain/lean-4.37.1-linux/bin:$PATH
rm -f $1.c $1-own Marked$1.txt
lake build Steps OwnStd $2 > build$1.txt 2>&1 || { grep -v ^trace build$1.txt | grep -A12 -E 'error' | cut -c1-500 | head -${3:-40}; exit 1; }
printf 'import Steps\nimport %s\n#eval Own.steps "%s.c" "%s.lean"\n' $2 $1 $2 > Go$1.lean; lake env lean Go$1.lean > Go$1.out 2>&1
if grep -q 'cells are copied\|not in the release build' Go$1.out; then
  lake build Marked > Marked$1.txt 2>&1 || { grep -A3 error: Marked$1.txt | head; }
  printf 'import Steps\nimport Marked\n#eval Own.steps "" "%s.lean" (tell := true)\n' $2 > GoMarked.lean; lake env lean GoMarked.lean 2>&1 | head -40; exit 1
fi
head -400 Go$1.out | cut -c1-900
./cc -O2 -fno-strict-aliasing -Wall -Wno-unused -Wno-comment -Wno-misleading-indentation -o $1-own $1.c 2>&1 | grep -E 'error|warning' | head -20; ls -la $1-own $1.c

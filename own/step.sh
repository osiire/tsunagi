# step.sh NAME PROG: the C of a program, and the program
cd ~/.cache/tsunagi-ownership/spike; W=$HOME/projs/tsunagi-ownership; export PATH=$W/.toolchain/lean-4.37.1-linux/bin:$PATH
lake build Steps OwnStd $2 2>&1 | grep -v ^trace | grep -A12 -E 'error' | cut -c1-500 | head -${3:-40}
printf 'import Steps\nimport %s\n#eval Own.steps "%s.c"\n' $2 $1 > Go$1.lean; lake env lean Go$1.lean 2>&1 | head -400 | cut -c1-900
gcc -O2 -fno-strict-aliasing -Wall -Wno-unused -Wno-comment -Wno-misleading-indentation -o $1-own $1.c 2>&1 | grep -E 'error|warning' | head -20; ls -la $1-own $1.c

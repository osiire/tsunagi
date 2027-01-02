# cmp.sh: generate, build both, compare the answers, and take the time of both by turns
set -e; cd ~/.cache/tsunagi-ownership/spike; W=$HOME/projs/tsunagi-ownership; export PATH=$W/.toolchain/lean-4.37.1-linux/bin:$PATH
lake build leanside OwnWork Emit 2>&1 | grep -A6 -E 'error|success' | cut -c1-400
lake env lean Go.lean 2>&1 | head -3 | cut -c1-300
./cc -O2 -w -o own main.c; ./cc -O1 -g -fsanitize=address,undefined -w -o own-san main.c
./own many.in c.out & a=$!; .lake/build/bin/leanside many.in lean.out & b=$!; ./own-san many.in s.out 2> san.txt & s=$!; wait $a; wait $b; wait $s || head -5 san.txt
cmp c.out lean.out && cmp s.out lean.out && echo "SAME $(stat -c %s lean.out) bytes, sanitizers said $(grep -c . san.txt) lines"
for r in 1 2; do echo " lean"; taskset -c 24 .lake/build/bin/leanside bench.in; echo " own"; taskset -c 24 ./own bench.in; done

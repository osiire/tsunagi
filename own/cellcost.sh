cd ~/.cache/tsunagi-ownership/spike; ./cc -O2 -fno-strict-aliasing -w -DCOUNT -o cell94 cell94.c
for n in 1000 100000 400000; do for k in 1 2; do
 taskset -c 24 .lake/build/bin/celltoday 2>/dev/null & t=$!; taskset -c 24 ./cell94 2>c94.err & o=$!; sleep .4
 taskset -c 26 python3 cellcost.py today 18391 $t $n; taskset -c 26 python3 cellcost.py new 18394 $o $n; kill -USR1 $o; sleep .1; grep -o 'moved into.*us)' c94.err; kill $t $o; wait $t $o 2>/dev/null; done; done
true

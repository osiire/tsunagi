# cells.sh: the program with cells, as it is today and made anew, get the same lines
cd ~/.cache/tsunagi-ownership/spike
for p in 94 95 96; do sed "s/N(18391ull)/N(183${p}ull)/" cell.c > cell$p.c; grep -q 183$p cell$p.c || exit 1; done
./cc -O2 -fno-strict-aliasing -w -o cell94 cell94.c & ./cc -O1 -g -DCHECK -DCOUNT -DSLACK=0 -DMARKS=2 -fsanitize=address,undefined -fno-strict-aliasing -w -o cell95 cell95.c & ./cc -O1 -g -DCHECK -DSLACK=4000 -DMARKS=200 -fsanitize=address,undefined -fno-strict-aliasing -w -o cell96 cell96.c & wait
# Each has a server of today to itself, as both keep what they were told.
for s in 1 2; do for p in 94 95 96; do
  taskset -c 24 .lake/build/bin/celltoday 2> celltoday.err & t=$!; taskset -c 25 ./cell$p 2> cell$p.err & o=$!; sleep .4
  echo "cell$p:"; timeout 50 python3 cells.py 18391 183$p $s$p ${1:-5000}; [ $p = 95 ] && kill -USR1 $o && sleep .1
  kill $t $o; wait $t $o 2>/dev/null; grep -v outside cell$p.err | head -4 | cut -c1-300; done; done

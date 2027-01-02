# HTTP and the program with cells, with four threads: the same as today's. 1 CASES LINES
cd ~/.cache/tsunagi-ownership/spike && mkdir -p thr; G="./cc -fno-strict-aliasing -w -I. -pthread -DTHREADS=4"
for p in 94 95; do sed "s/N(18391ull)/N(183${p}ull)/" http.c > thr/h$p.c; done; for p in 96 97; do sed "s/N(18392ull)/N(183${p}ull)/; s/N(18391ull)/N(183${p}ull)/" cell.c > thr/c$p.c; done
$G -O1 -g -DCHECK -DSHAKE=40 -fsanitize=address,undefined -o thr/h94 thr/h94.c & $G -O1 -g -DCHECK -DSHAKE=200 -fsanitize=thread -o thr/h95 thr/h95.c & $G -O1 -g -DCHECK -DSLACK=0 -DMARKS=2 -DSHAKE=40 -fsanitize=address,undefined -o thr/c96 thr/c96.c & $G -O1 -g -DCHECK -DSLACK=4000 -DMARKS=200 -DSHAKE=200 -fsanitize=thread -o thr/c97 thr/c97.c & wait
taskset -c 24 .lake/build/bin/httptoday 2>/dev/null & a=$!
(taskset -c 25,26 thr/h94 2>thr/err.h94 & o=$!; sleep .7; echo "http asan: $(taskset -c 30,31 timeout 90 python3 same.py 18391 18394 $1 41 | tail -2)"; kill $o; grep -v outside thr/err.h94 | head -5 | cut -c1-200) &
(taskset -c 27,28 thr/h95 2>thr/err.h95 & o=$!; sleep .7; echo "http tsan: $(taskset -c 30,31 timeout 90 python3 same.py 18391 18395 $1 42 | tail -2)"; kill $o; grep -v outside thr/err.h95 | head -25 | cut -c1-200) & b=$!
wait $b; sleep 1; wait -n 2>/dev/null; while pgrep -f same.py >/dev/null; do sleep .5; done; kill $a; wait $a 2>/dev/null
for p in 96 97; do taskset -c 24 .lake/build/bin/celltoday 2>/dev/null & a=$!; taskset -c 25-27 thr/c$p 2>thr/err.c$p & o=$!; sleep .7; echo "cells $p: $(taskset -c 30,31 timeout 90 python3 cells.py 18391 183$p 5$p $2 | tail -4 | cut -c1-300)"; kill $a $o; wait $a $o 2>/dev/null; grep -v outside thr/err.c$p | head -25 | cut -c1-200; done

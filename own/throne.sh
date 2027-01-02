# one.sh: the same tests with one thread, and thr.py with the program of today
cd ~/.cache/tsunagi-ownership/spike; mkdir -p thr; G="./cc -fno-strict-aliasing -w -I. -O1 -g -DCHECK -DSLACK=2000 -DMARKS=30 -DTHREADS=1 -fsanitize=address,undefined"
sed "s/N(18391ull)/N(18394ull)/" act.c > thr/a0.c; sed "s/N(18391ull)/N(18395ull)/" thr1.c > thr/t0.c; $G -o thr/a0 thr/a0.c & $G -o thr/t0 thr/t0.c & wait
export PATH=$HOME/projs/tsunagi-ownership/.toolchain/lean-4.37.1-linux/bin:$PATH; lake build thrtoday 2>&1 | grep -A4 error:
(taskset -c 24 python3 actors.py thr/a0 18394 > thr/act0 2>&1; echo "actors, 1 thread: $(grep -c '^ok' thr/act0) ok"; grep -v "^ok\|only the" thr/act0 | cut -c1-200) &
(taskset -c 25 thr/t0 2>thr/err.t0 & o=$!; sleep .5; echo "1 thread: $(taskset -c 30 timeout 60 python3 thr.py 18395 6 3 2 | tail -1)"; ls /proc/$o/fd | wc -l; kill $o; grep -v outside thr/err.t0 | head -5) &
(taskset -c 26-29 .lake/build/bin/thrtoday 2>/dev/null & o=$!; sleep .8; echo "today: $(taskset -c 31 timeout 60 python3 thr.py 18391 6 3 2 | tail -1)"; kill $o) & wait

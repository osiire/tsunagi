# viaspeed.sh build | http | 1 24 | 4 24-27: the programs of step 12 (r12, operations written by hand) and of now, in turn
cd ~/.cache/tsunagi-ownership/spike
if [ "$1" = build ]; then rm -f h-* x-http? x-store? x-measured?; for p in http measured store; do for t in 1 4; do gcc -O2 -fno-strict-aliasing -w -pthread -DTHREADS=$t -Ir12 -o h-$p$t r12/$p.c -L$HOME/projs/tsunagi-ownership/.toolchain/lean-4.37.1-linux/lib -l:libgmp.a & ./cc -O2 -fno-strict-aliasing -w -pthread -DTHREADS=$t -o x-$p$t $p.c & done; wait; done; exit; fi
m() { taskset -c $2 ./$1 2>/dev/null & p=$!; sleep .3; r=$(taskset -c 28-31 ~/.cache/tsunagi-steps/load $3 $4 30 2 2 | tail -1 | cut -d/ -f1); kill $p; wait $p 2>/dev/null; echo "$1 $r"; }
for i in 1 2 3 4 5; do for k in h x; do if [ $1 = http ]; then m $k-http1 24 18391 /plain; else m $k-measured$1 $2 18298 /; fi; done; done | sort | awk '{v[$1]=v[$1]" "$2} END {for (k in v) print k":"v[k]}' | sort

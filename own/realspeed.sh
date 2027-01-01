# realspeed.sh: Store and Measured, today and made anew. Programs on 1 or 4 cores, the load on 28-31.
cd ~/.cache/tsunagi-ownership/spike; B=$PWD
store() { d=$(mktemp -d -p $B spd.XXXX); (cd $d; exec taskset -c $2 $B/$1 2>/dev/null) & p=$!; sleep .4; r=$(taskset -c 28-31 ./lineload 18235 $4 3 $3 100000); m=$(awk '/VmHWM/{print int($2/1024)}' /proc/$p/status); c=$(ps -o cputime= -p $p | tr -d ' '); kill $p; wait $p 2>/dev/null; echo "store $3 $4 $5: $r, memory $m MB"; rm -rf $d; }
# 30 connections, as `http` lets those go that are more than 32 without a request.
web() { taskset -c $2 $B/$1 2>/dev/null & p=$!; sleep .4; r=$(taskset -c 28-31 ~/.cache/tsunagi-steps/load 18298 / 30 2 3 | tail -1); m=$(awk '/VmHWM/{print int($2/1024)}' /proc/$p/status); kill $p; wait $p 2>/dev/null; echo "measured $3: $r, memory $m MB"; }
T=.lake/build/bin; for i in ${R:-1 2 3}; do case $1 in
 get|mix|set) store store1 24 $1 64 "new 1"; store $T/storetoday 24 $1 64 "today on 1"; store store4 24-27 $1 64 "new 4"; store $T/storetoday 24-27 $1 64 "today on 4";;
 web) web measured1 24 "new 1"; web $T/measuredtoday 24 "today on 1"; web measured4 24-27 "new 4"; web $T/measuredtoday 24-27 "today on 4";; esac; done | sort

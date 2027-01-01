# memstore.sh PROGRAM: memory of Store after each of 6 rounds: all 100,000 names anew, then reading and writing
cd ~/.cache/tsunagi-ownership/spike; d=$(mktemp -d -p $PWD spd.XXXX); B=$PWD; (cd $d; exec taskset -c ${2:-24-27} $B/$1) 2>$d.err & p=$!; sleep .5; o=""
for i in $(seq ${4:-6}); do taskset -c 28-31 ./lineload 18235 64 2 mix 100000 >/dev/null; o="$o $(awk '/VmRSS/{printf "%d", $2/1024}' /proc/$p/status)"; done
kill -USR1 $p 2>/dev/null; sleep .1; [ -n "$3" ] && cat $d.err | cut -c1-600; kill $p; wait $p 2>/dev/null; echo "$1 MB:$o"; rm -rf $d $d.err

# boxcost.sh: what a letter costs, today and made anew: one thread on one core, and four threads on four
cd ~/.cache/tsunagi-ownership/spike
t() { a=$(date +%s%N); taskset -c $1 $2 $3 $4 || echo "ended with $?"; b=$(date +%s%N); echo "$3 $5 $(( (b-a) / ($4 * ${6:-1}) )) ns"; }
T=.lake/build/bin/boxtoday
for i in 1 2 3; do
  t 24 ${T}1 ping 100000 "today 1 thread"; t 24 ./box-own ping 2000000 "new 1 thread"; t 24-27 ${T}4 ping 50000 "today 4 threads"; t 24-27 ./box4 ping 200000 "new 4 threads"
  t 24 ${T}1 text 50000 "today 1 thread"; t 24 ./box-own text 1000000 "new 1 thread"; t 24-27 ${T}4 text 50000 "today 4 threads"; t 24-27 ./box4 text 200000 "new 4 threads"
  t 24 ${T}1 flow 200 "today 1 thread" 1000; t 24 ./box-own flow 5000 "new 1 thread" 1000; t 24-27 ${T}4 flow 200 "today 4 threads" 1000; t 24-27 ./box4 flow 2000 "new 4 threads" 1000
done | sort -V | awk '{k=$0; sub(/ [0-9]+ ns$/,"",k); v[k]=v[k]" "$(NF-1)} END {for (k in v) print k":"v[k]}' | sort

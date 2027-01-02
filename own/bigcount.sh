# bigcount.sh: Measured as it is today and made anew count the same large numbers.
cd ~/.cache/tsunagi-ownership/spike
one() { taskset -c 29 $1 >/dev/null 2>&1 & p=$!; sleep .5
  for n in 5 4611686018427387903 4611686018427387904 18446744073709551616 99999999999999999999999 1$(printf '0%.0s' $(seq 300)) 1$(printf '7%.0s' $(seq 800)); do curl -m 3 -s -o /dev/null -w "%{http_code}\n" -d "count=$n" http://127.0.0.1:18298/order; done
  curl -m 3 -s http://127.0.0.1:18299/metrics | grep "^shop_orders"; kill $p && echo "ran to the end"; sleep .3; }
one .lake/build/bin/measuredtoday > rnd/bigcount.a; one ./measured-own > rnd/bigcount.b; cmp rnd/bigcount.a rnd/bigcount.b && echo "the same"; cat rnd/bigcount.b

# scale.sh: Measured with four threads on 1 to 4 cores
cd ~/.cache/tsunagi-ownership/spike; for i in 1 2 3; do for c in "24 1" "24-25 2" "24-26 3" "24-27 4"; do set -- $c; taskset -c $1 ./measured4 2>/dev/null & p=$!; sleep .3; r=$(taskset -c 28-31 ~/.cache/tsunagi-steps/load 18298 / 30 2 3 | tail -1 | cut -c1-34); echo "measured4 on $2 cores $r"; kill $p; wait $p 2>/dev/null; done; done | sort

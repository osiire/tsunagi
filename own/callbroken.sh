# callbroken.sh 0|1: see callbroken.py. HTTP of today is beside it.
cd ~/.cache/tsunagi-ownership/spike; taskset -c 24 .lake/build/bin/httptoday 2>/dev/null & a=$!; sleep .5; python3 callbroken.py $1; kill $a; wait $a 2>/dev/null

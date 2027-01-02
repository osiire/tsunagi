# pair.sh CASES: make the HTTP server, and compare it with today's
cd ~/.cache/tsunagi-ownership/spike; export PATH=$HOME/projs/tsunagi-ownership/.toolchain/lean-4.37.1-linux/bin:$PATH; lake build httptoday 2>&1 | grep -A5 error; bash step.sh http HttpProg > out.txt 2>&1; grep -v '^p_' out.txt | cut -c1-300 | head -12
sed 's/N(18391ull)/N(18394ull)/' http.c > http94.c
./cc -O1 -g -DCHECK -fsanitize=address,undefined -fno-strict-aliasing -w -o http94-san http94.c & ./cc -O2 -fno-strict-aliasing -w -o http94 http94.c & wait
taskset -c 25 .lake/build/bin/httptoday 2>today.txt & a=$!
for x in "http94-san 1 $1" "http94 2 $1" "http94-san 3 $1"; do set -- $x; taskset -c 24 ./$1 2>san.txt & b=$!; sleep .5; taskset -c 26-31 timeout 100 python3 same.py 18391 18394 $3 $2; kill $b; wait $b 2>/dev/null; grep -c . san.txt; head -5 san.txt | cut -c1-300; done; kill $a

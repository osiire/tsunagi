#!/bin/sh
# Compares the table in Tsunagi/Linux/Spec.lean with the kernel, and then checks that wrong tables are noticed.
# `real.sh CALLS PROGRAM`: PROGRAM is Real.lean, compiled (tests/all.sh does it). Ports 18190 to 18205 must be free.
cd "$(dirname "$0")/../.." || exit 1
real=$(realpath "$2"); d=$(mktemp -d); trap 'rm -rf "$d"; kill $writer' EXIT
low="nice -n 19 ionice -c3"
try() { # DIRECTORY SEED CALLS BREAK FILES: with few descriptors, so that they run out
  mkdir "$d/$1"; cd "$d/$1" || exit 1
  echo hello > a; echo old > b; mkdir directory; ln -s /etc/passwd link; mkfifo pipe
  ulimit -n "$5"
  # One of them has a terminal.
  if [ "$1" = s1 ]; then exec $low timeout 25 script -qec "$real $2 $3 $4 $5 < $6" /dev/null < /dev/null > "$d/$1.log" 2>&1; fi
  exec $low timeout 25 "$real" "$2" "$3" "$4" "$5" < "$6" > "$d/$1.log" 2>&1
}
ln -s /dev/null "$d/in0"; echo some text > "$d/in1"; mkfifo "$d/in2"; sleep 60 <> "$d/in2" > "$d/in2" 2>&1 & writer=$!
pids=; for seed in 0 1 2; do (try "s$seed" $seed "${1:-60000}" 0 $((34 + 20 * seed)) "$d/in$seed") & pids="$pids $!"; done
bad=0; for p in $pids; do wait "$p"; r=$?; [ $r = 0 ] || bad=1; [ $r != 124 ] || echo "no end: a call waits, or the test is too slow"; done
if [ $bad = 1 ]; then echo "FAIL the kernel does what the table does not say"; for l in "$d"/s*.log; do tail -n 4 "$l"; done; exit 1; fi
cat "$d"/s*.log | grep '^[a-zA-Z/ ]* [a-z0-9]* *[0-9]*.\?$' | awk '{n[$1" "$2]+=$3; all+=$3} END {for (k in n) print k, n[k]; print all, "calls agree with the table"}' | sort

wrong=0
for b in 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 17 18 19 20 21 22 23 24 25 26 27 28 29 30 31; do
  if (try "b$b" 3 60000 $b 54 /dev/null); then echo "FAIL the wrong table $b was not noticed"; bad=1; else wrong=$((wrong + 1)); echo "noticed, as it should be: wrong table $b: $(head -n 1 "$d/b$b.log")"; fi
done
[ $bad = 1 ] || echo "PASS: the kernel agrees with the table, and all $wrong wrong tables were noticed"
exit $bad

#!/bin/sh
# Looks for two threads that use the same memory without a lock, in `sys.c` and in the values of Lean that go from one to the other.
# Needs the ThreadSanitizer of gcc (`libtsan`). It sees only what happens in this run. Then it checks that two mistakes are noticed.
cd "$(dirname "$0")/../.." || exit 1
lean=$(realpath ".toolchain/lean-$(sed 's/.*:v//' lean-toolchain)-linux" 2> /dev/null); [ -x "$lean/bin/lean" ] || lean=$(lean --print-prefix)
d=$(mktemp -d); trap 'rm -rf "$d"' EXIT
lake env lean -c "$d/Races.c" tests/linux/Races.lean || exit 1
# The runtime of Lean is not watched, and reuses memory. The tool would take that for a mistake, so here nothing is given back.
echo 'void leak(void *o) { (void)o; }' > "$d/leak.c"
sed '/lean_mark_mt(/d' Tsunagi/Linux/sys.c > "$d/unmarked.c"
awk '/c->answers, what/ {print; getline; next} /pthread_mutex_lock\(&c->lock\)/ {held = $0; getline; if ($0 !~ /c->answers, what/) print held; else {print; getline; next}} {print}' Tsunagi/Linux/sys.c > "$d/unlocked.c"
for x in unmarked unlocked; do if cmp -s Tsunagi/Linux/sys.c "$d/$x.c"; then echo "FAIL $x is no mistake any more, see races.sh"; exit 1; fi; done
try() { # NAME SYS.C SECONDS
  cc -g -O1 -w -fsanitize=thread "-I$lean/include" -Dlean_dec_ref_cold=leak -o "$d/$1" "$d/Races.c" "$2" "$d/leak.c" "-L$lean/lib/lean" -lleanshared "-Wl,-rpath,$lean/lib/lean" > "$d/$1.cc" 2>&1 || { echo "FAIL cc"; head -20 "$d/$1.cc"; return 2; }
  timeout "$3" "$d/$1" > "$d/$1.log" 2>&1
}
try good Tsunagi/Linux/sys.c 60 & a=$!; try unmarked "$d/unmarked.c" 15 & b=$!; try unlocked "$d/unlocked.c" 15 & c=$!
bad=0
wait $a || { bad=1; echo "FAIL a race"; head -60 "$d/good.log"; cat "$d/good.cc" | head -20; }
grep answers "$d/good.log"
# A race, a wrong answer, a crash, or answers that never come: all of these are noticed.
for x in "$b unmarked" "$c unlocked"; do
  wait "${x% *}"; r=$?
  case $r in 0) echo "FAIL ${x#* } was not noticed"; bad=1;; 2) echo "FAIL ${x#* }"; cat "$d/${x#* }.cc" | head -20; bad=1;; *) echo "${x#* }: noticed, status $r";; esac
done
exit $bad

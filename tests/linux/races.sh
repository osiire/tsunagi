#!/bin/sh
# Looks for two threads that use the same memory without a lock, in `sys.c` and in the values of Lean that go from one to the other.
# Needs the ThreadSanitizer of gcc (`libtsan`). It sees only what happens in this run. Then it checks that eight mistakes are noticed.
cd "$(dirname "$0")/../.." || exit 1
lean=$(realpath ".toolchain/lean-$(sed 's/.*:v//' lean-toolchain)-linux" 2> /dev/null); [ -x "$lean/bin/lean" ] || lean=$(lean --print-prefix)
d=$(mktemp -d); trap 'rm -rf "$d"' EXIT
lake env lean -c "$d/Races.c" tests/linux/Races.lean || exit 1
# The tool does not see into the runtime of Lean. If one thread gave memory back there and another got it, that would look like a race.
# So here no memory is used twice. What is given back is overwritten: whoever counts wrongly and still uses it gets nonsense or crashes.
# The runtime is linked into the program for this, since only then all of it can be led here.
# Nor does it see wrong counting: under it, `lean.h` always counts with atomic instructions. So `counted_for_all` looks whether what came is marked.
cat > "$d/keep.c" << 'END'
#include <lean/lean.h>
void __wrap_mi_free(void *o) { if (o) for (size_t n = mi_usable_size(o) / 8, i = 0; i < n; i++) ((volatile size_t *)o)[i] = 0x5555555555555555; }
void __wrap_mi_free_size(void *o, size_t n) { (void)n; __wrap_mi_free(o); }
uint8_t counted_for_all(b_lean_obj_arg pair) {
  if (lean_is_st(pair)) return 0;
  for (lean_object *l = lean_ctor_get(pair, 1); !lean_is_scalar(l); l = lean_ctor_get(l, 1))
    if (lean_is_st(l) || lean_is_st(lean_ctor_get(l, 0))) return 0;
  return 1;
}
END
cc -O1 -w "-I$lean/include" -c -o "$d/keep.o" "$d/keep.c" || exit 1
sed '/lean_mark_mt(/d' Tsunagi/Linux/sys.c > "$d/unmarked.c"
awk '/c->answers, what/ {print; getline; next} /pthread_mutex_lock\(&c->lock\)/ {held = $0; getline; if ($0 !~ /c->answers, what/) print held; else {print; getline; next}} {print}' Tsunagi/Linux/sys.c > "$d/unlocked.c"
# The same for what is sent beside the answers.
sed '/^lean_obj_res tsunagi_linux_post(/,/^}/{/lean_mark_mt(/d}' Tsunagi/Linux/sys.c > "$d/unmarkedbox.c"
sed '/^lean_obj_res tsunagi_linux_post(/,/^}/{/pthread_mutex_/d}' Tsunagi/Linux/sys.c > "$d/unlockedbox.c"
sed '/^static lean_object \*change(/,/^}/{/  mark(out)/d}' Tsunagi/Linux/sys.c > "$d/unmarkedcell.c"
sed '/^static lean_object \*change(/,/^}/{/pthread_mutex_/d}' Tsunagi/Linux/sys.c > "$d/unlockedcell.c"
sed '/^lean_obj_res tsunagi_linux_rest(/,/^}/{/pthread_mutex_.*c->lock/d}' Tsunagi/Linux/sys.c > "$d/unlockedrest.c"
sed '/^lean_obj_res tsunagi_linux_rest(/,/^}/{/pthread_mutex_.*m->waiting/d}' Tsunagi/Linux/sys.c > "$d/unlockedwait.c"
for x in unmarked unlocked unmarkedbox unlockedbox unmarkedcell unlockedcell unlockedwait unlockedrest; do if cmp -s Tsunagi/Linux/sys.c "$d/$x.c"; then echo "FAIL $x is no mistake any more, see races.sh"; exit 1; fi; done
try() { # NAME SYS.C SECONDS
  cc -g -O1 -w -fsanitize=thread "-I$lean/include" -o "$d/$1" "$d/Races.c" "$2" "$d/keep.o" -Wl,--wrap=mi_free,--wrap=mi_free_size "-L$lean/lib/lean" "-L$lean/lib" \
    -Wl,--start-group -lStd -lInit -lleanrt -lcadical -l:libc++.a -l:libc++abi.a -l:libunwind.a -l:libgmp.a -l:libuv.a -l:libssl.a -l:libcrypto.a -Wl,--end-group -ldl -lrt -lm -Wl,--gc-sections > "$d/$1.cc" 2>&1 || { echo "FAIL cc"; head -20 "$d/$1.cc"; return 2; }
  # No memory is used twice, so what goes round for ever would take all there is. The right one needs 1.2 GB.
  TSAN_OPTIONS=hard_rss_limit_mb=3000 timeout "$3" "$d/$1" > "$d/$1.log" 2>&1
}
try good Tsunagi/Linux/sys.c 60 & a=$!; try unmarked "$d/unmarked.c" 15 & b=$!; try unlocked "$d/unlocked.c" 15 & c=$!
try unmarkedbox "$d/unmarkedbox.c" 15 & e=$!; try unlockedbox "$d/unlockedbox.c" 15 & f=$!
wait $b; b=$?; wait $c; c=$?; wait $e; e=$?; wait $f; f=$?
try unmarkedcell "$d/unmarkedcell.c" 15 & g=$!; try unlockedcell "$d/unlockedcell.c" 15 & h=$!; try unlockedwait "$d/unlockedwait.c" 15 & i=$!; try unlockedrest "$d/unlockedrest.c" 15 & j=$!
wait $g; g=$?; wait $h; h=$?; wait $i; i=$?; wait $j; j=$?
bad=0
wait $a || { bad=1; echo "FAIL a race"; head -60 "$d/good.log"; cat "$d/good.cc" | head -20; }
grep answers "$d/good.log"
# A race, a wrong answer, a crash, or answers that never come: all of these are noticed.
for x in "$b unmarked" "$c unlocked" "$e unmarkedbox" "$f unlockedbox" "$g unmarkedcell" "$h unlockedcell" "$i unlockedwait" "$j unlockedrest"; do
  r=${x% *}
  case $r in 0) echo "FAIL ${x#* } was not noticed"; bad=1;; 2) echo "FAIL ${x#* }"; cat "$d/${x#* }.cc" | head -20; bad=1;; *) echo "${x#* }: noticed, status $r";; esac
done
exit $bad

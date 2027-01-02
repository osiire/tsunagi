# realsan.sh: Store and Measured with their tests of today, with AddressSanitizer, ThreadSanitizer and one thread
cd ~/.cache/tsunagi-ownership/spike; mkdir -p thr; G="./cc -fno-strict-aliasing -w -I. -pthread -O1 -g -DCHECK -DSLACK=20000 -DMARKS=300 $MORE"; export ASAN_OPTIONS=detect_leaks=0 TSAN_OPTIONS=halt_on_error=0:report_signal_unsafe=1
for k in ${@:-tsan asan one}; do case $k in tsan) F="-DTHREADS=4 -DSHAKE=20 -fsanitize=thread";; asan) F="-DTHREADS=4 -DSHAKE=20 -fsanitize=address,undefined -fno-sanitize=alignment";; one) F="-DTHREADS=1 -fsanitize=address,undefined -fno-sanitize=alignment";; esac
  sed "s/N(18235ull)/N(18235ull)/" store.c > /dev/null; $G $F -o thr/store-$k store.c & $G $F -o thr/measured-$k measured.c & done; wait
one() { # the programs write what they find to stderr, which the tests keep for themselves
  export ASAN_OPTIONS=$ASAN_OPTIONS:log_path=$PWD/thr/log.$1.$3 TSAN_OPTIONS=$TSAN_OPTIONS:log_path=$PWD/thr/log.$1.$3 UBSAN_OPTIONS=log_path=$PWD/thr/log.$1.$3
  rm -f thr/log.$1.$3.*; timeout 80 python3 -B realtest.py $1 thr/$2-$3 $4 > thr/out.$1.$3 2>&1; echo "$2 $3: $(grep -c '^ok' thr/out.$1.$3) ok, $(grep -c '^FAIL' thr/out.$1.$3) failed, ended '$(tail -1 thr/out.$1.$3 | cut -c1-200)', logs $(ls thr/log.$1.$3.* 2>/dev/null | wc -l)"; grep '^FAIL' thr/out.$1.$3 | cut -c1-300; }
for k in ${@:-tsan asan one}; do one store store $k 18235 & one metrics measured $k 18298 & wait; done

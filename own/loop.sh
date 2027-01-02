# loop.sh: LoopProg.lean by Lean and made anew, with the memory of a loop tidied in almost every round. It leaves what tidybroken.py needs.
cd ~/.cache/tsunagi-ownership/spike; export PATH=$HOME/projs/tsunagi-ownership/.toolchain/lean-4.37.1-linux/bin:$PATH; mkdir -p rnd/tb
lake build looptoday 2>&1 | grep -A6 error: | head -30; .lake/build/bin/looptoday 2> rnd/tb/loop.want; wc rnd/tb/loop.want
rm -f rnd/tb/loop.c; printf 'import Steps\nimport LoopProg\n#eval Own.steps "rnd/tb/loop.c" "LoopProg.lean"\n' > Goloop.lean; lake env lean Goloop.lean 2>&1 | grep -A5 "error\|copied" | cut -c1-500
grep -c "ownText(x" rnd/tb/loop.c
./cc -O1 -g -DCHECK -DTIDY=0 -DTIMES=0 -DCHUNK=128 -fsanitize=address -fno-strict-aliasing -w -pthread -o rnd/tb/loop rnd/tb/loop.c && ASAN_OPTIONS=detect_leaks=0 rnd/tb/loop 2> rnd/tb/loop.got; cmp rnd/tb/loop.got rnd/tb/loop.want && echo same; grep "ERROR\|^ *#" rnd/tb/loop.got | head -12 | cut -c1-140

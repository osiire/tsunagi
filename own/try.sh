cd ~/.cache/tsunagi-ownership/spike; export PATH=$HOME/projs/tsunagi-ownership/.toolchain/lean-4.37.1-linux/bin:$PATH
lake build tryside Emit 2>&1 | grep -A9 error | cut -c1-300; lake env lean Gotry.lean > try.out 2>&1; grep -v '^p_' try.out | cut -c1-200 | head -30
./cc -O1 -g -DCHECK -fsanitize=address,undefined -fno-strict-aliasing -w -o try trymain.c 2>&1 | head; ./try > t1.txt 2> t1.err; .lake/build/bin/tryside > t2.txt; head -3 t1.err; cmp t1.txt t2.txt && echo "SAME as Lean, $(wc -l < t2.txt) lines"; diff t1.txt t2.txt | head -8

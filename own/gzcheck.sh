cd ~/.cache/tsunagi-ownership/spike
./cc -O2 -fno-strict-aliasing -w -o gzm gzmany.c & ./cc -O2 -DCHECK -fno-strict-aliasing -w -o gzm-check gzmany.c & ./cc -O1 -g -DCHECK -fsanitize=address,undefined -fno-strict-aliasing -w -o gzm-san gzmany.c & wait
./gzm < gz.in > 1.out & ./gzm-check < gz.in > 3.out 2> 3.err & ./gzm-san < gz.in > 4.out 2>4.err & .lake/build/bin/gzsidemany > 2.out & wait
for i in 1 3 4; do cmp $i.out 2.out && echo "$i same as Lean"; done; cat 3.err 4.err | head -4 | cut -c1-200

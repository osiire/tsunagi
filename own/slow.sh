# slow.sh C: HTTP as it is today and the one of this C file, with slow readers. Then how often Linux took all, and how often not.
cd ~/.cache/tsunagi-ownership/spike; sed 's/N(18391ull)/N(18398ull)/' $1 > rnd/slow.c; ./cc -O1 -g -DCHECK -fsanitize=address,undefined -fno-sanitize=alignment -fno-strict-aliasing -w -I. -o rnd/slow rnd/slow.c || exit 1
taskset -c 24 .lake/build/bin/httptoday 2>/dev/null & a=$!; taskset -c 25 strace -f -qq -e trace=sendto -o rnd/slow.tr ./rnd/slow 2>rnd/slow.err & b=$!; sleep .8
timeout 60 python3 slow.py 18391 18398; pkill -P $b; kill $a; sleep .3
awk -F'[,=)]' '/sendto/{n=split($0,q,", "); split($0,z," = "); split(z[2],r," "); if (r[1]<0) bad++; else if (r[1]+0 < q[n-3]+0) part++; else all++} END {print "sendto: all " all ", a part " part ", not now " bad}' rnd/slow.tr; head -3 rnd/slow.err

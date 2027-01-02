# storespeed.sh: Store of r12 and of now, in turn, with set and with get
cd ~/.cache/tsunagi-ownership/spike; B=$PWD
m() { d=$(mktemp -d -p $B spd.XXXX); (cd $d; exec taskset -c 24 $B/$1 2>/dev/null) & p=$!; sleep .3; r=$(taskset -c 28-31 ./lineload 18235 64 2 $2 100000); kill $p; wait $p 2>/dev/null; rm -rf $d; echo "$2 $1 $r"; }
for i in 1 2 3; do for w in set get; do m h-store1 $w; m x-store1 $w; done; done | sort

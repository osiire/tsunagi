# rand.sh SEED [FUNCTIONS]: one file of random functions, in Lean and in C. Seed 0 is OwnNest.lean, written by hand.
cd ~/.cache/tsunagi-ownership/spike; export PATH=$HOME/projs/tsunagi-ownership/.toolchain/lean-4.37.1-linux/bin:$PATH
s=$1; d=rnd/$s; mkdir -p $d; if [ $s = 0 ]; then cp OwnNest.lean $d/R0.lean; elif [ $s = prims ]; then cp PrimSide.lean $d/Rprims.lean; else python3 rand.py $s ${2:-60} $d/R$s.lean || exit 1; fi
P=$(lake env printenv LEAN_PATH):$PWD/$d
export LEAN_PATH=$P
lean -o $d/R$s.olean -i $d/R$s.ilean $d/R$s.lean > $d/lean.out 2>&1; if grep -q 'error' $d/lean.out; then echo "seed $s: not valid"; grep -A4 error $d/lean.out | head -8; exit 1; fi
printf 'import Emit\nimport R%s\nset_option maxHeartbeats 0\n#eval Own.Write.writeAll [``Rand.all] "%s/r.c"\n' $s $d > $d/Go.lean; printf 'import R%s\ndef main : IO Unit := do for i in [0:12] do IO.print (Rand.all i)\n' $s > $d/Side.lean
lean $d/Go.lean > $d/go.out 2>&1 &
lean -R $d -c $d/R.c $d/R$s.lean > /dev/null 2>&1; lean -R $d -c $d/Side.c $d/Side.lean && leanc -O1 -w -o $d/side $d/R.c $d/Side.c 2> $d/leanc.out; wait
[ -f $d/r.c ] || { echo "seed $s: no C"; grep -v '^p_' $d/go.out | grep -v copies | head -5; exit 1; }
printf '#include "r.c"\nint main(void) { stay(); leave(0); here.at = here.end = 0; more(&here, 8); for (int i = 0; i < 12; i++) { again(); Bytes *r = (Bytes *)f_Rand_all(N(i)); fwrite(r->d, 1, r->size, stdout); } if (!tidied) fprintf(stderr, "never tidied\\n"); else fprintf(stderr, "tidied %%lu\\n", tidied); }\n' > $d/main.c
./cc -O1 -g -I. -DCHECK -DCHUNK=${CH:-256} -DTIDY=0 -DTIMES=0 -fsanitize=address,undefined -fno-strict-aliasing -w -o $d/own $d/main.c 2>&1 | grep -E 'error' -A3 | head -12
$d/side > $d/a.txt 2> $d/a.err; $d/own > $d/b.txt 2> $d/b.err
if cmp -s $d/a.txt $d/b.txt && [ -s $d/a.txt ]; then echo "seed $s: same, $(wc -l < $d/a.txt) lines, $(grep -o 'who owns.*' $d/go.out | cut -c1-170)"; rm -f $d/own $d/side $d/*.c; else echo "seed $s: DIFFERENT $(grep -vh 'outside of an array\|PANIC\|index out' $d/b.err | head -2)"; diff $d/a.txt $d/b.txt | head -4 | cut -c1-300; fi

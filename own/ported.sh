# ported.sh NAME...: programs of `programs/` with the ports of the tests, as tests/all.sh has them, made by the generator.
# They go to ../ported/bin: MADE=.../ported/bin is for the tests. FLAGS are for gcc.
here=$HOME/.cache/tsunagi-ownership/spike; root=$HOME/projs/tsunagi-ownership; d=$HOME/.cache/tsunagi-ownership/ported; mkdir -p $d/p $d/bin $d/c
export PATH=$root/.toolchain/lean-4.37.1-linux/bin:$PATH
cd $root/programs; cp -r */ $d/p; cp $root/lean-toolchain $d/p; sed "s|path = \"..|path = \"$root|" lakefile.toml > $d/p/lakefile.toml
cd $d/p; sed "s/^public import Tsunagi.Tls$/&\npublic import Tsunagi.TlsInside/" Fetch/Main.lean > FetchInside.lean; printf '\n[[lean_exe]]\nname = "fetchinside"\nroot = "FetchInside"\n' >> lakefile.toml
port() { sed -i "s/$2/$3/" "$1.lean"; }
eval "$(grep '^port Files/Main' $root/tests/all.sh)"
roots=; for n in "$@"; do roots="$roots +$(grep -A1 "^name = \"$n\"$" lakefile.toml | sed -n 's/^root = "\(.*\)"/\1/p')"; done
lake build $roots > $d/log 2>&1 || { grep -A5 "error" $d/log | head -20; exit 1; }
path=$(lake env printenv LEAN_PATH)
export here d path FLAGS
paste -d' ' <(printf '%s\n' "$@") <(printf '%s\n' $roots) | xargs -P ${P:-3} -L1 bash -c 'n=$0; r=${1#+}; rm -f $d/bin/$n $d/c/$n.c; f=$d/p/$(echo $r | tr . /).lean
printf "import Steps\nimport %s\n#eval Own.steps \"%s\" \"%s\"\n" $r $d/c/$n.c $f > $d/c/Go_$n.lean; LEAN_PATH=$path:$here/.lake/build/lib/lean lean $d/c/Go_$n.lean > $d/c/$n.txt 2>&1
[ -f $d/c/$n.c ] && $here/cc ${FLAGS:--O1} -fno-strict-aliasing -w -pthread -o $d/bin/$n $d/c/$n.c > $d/c/$n.cc 2>&1
if [ -f $d/bin/$n ]; then echo "$n made"; else echo "$n NOT made"; grep -h -A3 "error\|copied" $d/c/$n.txt $d/c/$n.cc | head -5 | cut -c1-250; fi'

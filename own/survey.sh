# survey.sh LIST: every program of `programs/`, through the generator and gcc. What is missing goes to sv/NAME.txt
cd ~/.cache/tsunagi-ownership/spike; export PATH=$HOME/projs/tsunagi-ownership/.toolchain/lean-4.37.1-linux/bin:$PATH; mkdir -p sv
xargs -P ${P:-4} -L1 bash -c 'n=$0; r=$1; rm -f sv/$n.c sv/$n; f=$HOME/projs/tsunagi-ownership/programs/$(echo $r | tr . /).lean
printf "import Steps\nimport %s\n#eval Own.steps \"sv/%s.c\" \"%s\"\n" $r $n $f > sv/Go_$n.lean; s=$(date +%s); timeout 100 lake env lean sv/Go_$n.lean > sv/$n.txt 2>&1; e=$(date +%s)
if [ -f sv/$n.c ]; then ./cc -O1 -fno-strict-aliasing -w -pthread -o sv/$n sv/$n.c > sv/$n.cc 2>&1; fi
echo "$n: $((e-s)) s; $(if [ -f sv/$n ]; then echo made; elif [ -f sv/$n.c ]; then grep "error" sv/$n.cc | sed "s/.*error: //" | cut -c1-90 | sort | uniq -c | sort -rn | head -6 | tr "\n" "|"; else grep -A3 "error\|copied" sv/$n.txt | cut -c1-260 | head -4 | tr "\n" "|"; fi)"' < $1

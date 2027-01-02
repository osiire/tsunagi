# allc.sh: the C of HTTP, Store, Measured and the threads, as Steps makes it now
cd ~/.cache/tsunagi-ownership/spike; export PATH=$HOME/projs/tsunagi-ownership/.toolchain/lean-4.37.1-linux/bin:$PATH
lake build Steps OwnStd Straight HttpProg StoreProg MeasuredProg ThrProg ActProg CellProg 2>&1 | grep -A8 "error"
printf "act ActProg\ncell CellProg\nhttp HttpProg\nstore StoreProg\nmeasured MeasuredProg\nthr1 ThrProg\n" | xargs -P 3 -L1 bash -c 'rm -f $0.c; printf "import Steps\nimport %s\n#eval Own.steps \"%s.c\" \"%s.lean\"\n" $1 $0 $1 > Go$0.lean; lake env lean Go$0.lean > Go$0.out 2>&1; grep -A9 "error\|copied" Go$0.out | cut -c1-500; [ -f $0.c ] && ./cc -O2 -fno-strict-aliasing -w -pthread -o $0-own $0.c 2>&1 | grep -E "error" -A3 | head -40; ls -la $0.c'

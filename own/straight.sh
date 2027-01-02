# straight.sh: HTTP, Store, Measured and the threads, with `send`, `sendRest` and `receive` made from `perform`. They are x-*.c
cd ~/.cache/tsunagi-ownership/spike; export STRAIGHT=1 PATH=$HOME/projs/tsunagi-ownership/.toolchain/lean-4.37.1-linux/bin:$PATH
lake build Steps OwnStd Straight HttpProg StoreProg MeasuredProg ThrProg 2>&1 | grep -A8 "error"
printf "http HttpProg\nstore StoreProg\nmeasured MeasuredProg\nthr1 ThrProg\n" | xargs -P 3 -L1 bash -c 'printf "import Steps\nimport %s\n#eval Own.steps \"x-%s.c\" \"%s.lean\"\n" $1 $0 $1 > GoX$0.lean; lake env lean GoX$0.lean > GoX$0.out 2>&1; grep -A5 error GoX$0.out; ./cc -O2 -fno-strict-aliasing -w -pthread -o x-$0 x-$0.c 2>&1 | grep -E "error" -A3 | head; ls -la x-$0.c'

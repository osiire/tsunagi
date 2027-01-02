# toolsrun.sh: `tests/tools.py` with the programs made anew, each with its own port
cd ~/.cache/tsunagi-ownership/spike; export ASAN_OPTIONS=detect_leaks=0; mkdir -p made; k=0
for t in ${@:-sizes limited names watch status meter mirror}; do k=$((k+1)); (timeout 90 python3 -B toolstest.py made $t $((18430+k)) > made/$t.txt 2>&1; r=$?; echo "$t: $(grep -c '^ok' made/$t.txt) ok, $(grep -c '^FAIL' made/$t.txt) failed, status $r"; grep "^FAIL\|Error" made/$t.txt | cut -c1-420 | head -6) & [ $((k%4)) = 0 ] && wait; done; wait

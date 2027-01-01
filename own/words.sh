# words.sh: the bad lines are told, with `copy` nothing is, and each `copy` less brings its line back
cd ~/.cache/tsunagi-ownership/spike; export PATH=$HOME/projs/tsunagi-ownership/.toolchain/lean-4.37.1-linux/bin:$PATH
bash bad.sh | tail -2; echo "== with copy"; bash step.sh good OwnGood 2>&1 | grep -v '^p_' | cut -c1-300
echo "== one copy less at a time: each must be told again, at its line"
for n in $(grep -n COPIES OwnGood.lean | grep -v 'in a comment' | cut -d: -f1); do sed "${n}s/copy //" OwnGood.lean > OwnLess.lean; bash step.sh less OwnLess 2>&1 | grep -oE '^error: [A-Za-z]+.lean:[0-9]+' | tr '\n' ' ' | sed "s/^/$n -> /"; echo; done

# The decision made wrong on purpose: do the examples see it?
cd ~/.cache/tsunagi-ownership/spike; cp Give.lean Give.keep
try_() { python3 - "$1" "$2" <<'P'
import sys; s=open('Give.keep').read(); assert s.count(sys.argv[1])>=1; open('Give.lean','w').write(s.replace(sys.argv[1],sys.argv[2],1))
P
echo "== $3"; bash try.sh 2>&1 | grep -E 'SAME|handed over|differ|error' | head -3; }
try_ "q == r && (l.isPrefixOf p || p.isPrefixOf l)" "false" "nobody is ever needed later"
try_ "if i.keeps.contains j then t := t ++ e.taintOf f; e := e.share f" "if false then t := t ++ e.taintOf f; e := e.share f" "a result never has anything of the inputs"
try_ "(if own then .node [] else .sh) (if free" "(.node []) (if free" "what grew is always owned"
try_ "if s.follow p == .sh then copies" "if false then copies" "never copy before a call"
cp Give.keep Give.lean; bash try.sh | tail -1

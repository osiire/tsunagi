cd ~/.cache/tsunagi-ownership/spike; bash step.sh bad OwnBad > bad.out 2>&1; grep -v '^p_' bad.out | cut -c1-330; python3 bad.py < bad.out

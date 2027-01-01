"""What `step.sh` says of OwnBad.lean, against the lines with COPIES in it"""
import re, sys
want={(i,m.group(1)) for i,l in enumerate(open('OwnBad.lean'),1) if (m:=re.search(r'-- COPIES (\w+)$',l))}
text=sys.stdin.read(); got=set()
for l in text.split('\n'):
    if l.startswith('error:'): m=re.match(r'error: OwnBad.lean:(\d+): (.*)',l); got.add((int(m.group(1)),re.search(r'`(\w+)`(?= is| changes|\. That|,| again|\.)',m.group(2).replace('`far` changes','')).group(1)) if m else l)
print('as it should be,' if want==got else 'WRONG', len(want),'lines'); print('missing',want-got,'too many',got-want) if want!=got else None

"""Breaks the generated program or its runtime in one place at a time. Does cells.py see it? Four at a time, each with a server of today to itself."""
import re, subprocess, time
from concurrent.futures import ThreadPoolExecutor
c=open('cell.c').read(); h=open('calls.h').read()+'\0'+open('tasks.h').read(); o=open('own.h').read()
def one(s,a,b,n=1):
    assert s.count(a)>=1,a; return s.replace(a,b,n)
cases=[('as it is',c,h,o),
 ('readers get no copy',re.sub(r'\bapart\(FIELD','(FIELD',c),h,o),
 ('readers get a copy of the outer array only',c,one(h,'V y = apart(d[i]); if (y != d[i]) d[i] = y;',''),o),
 ('an array of the region is given out as it is',c,one(h,'case LIST: {\n','case LIST: { if (!inCells(A(x)->d)) return x;\n'),o),
 ('what is written into arrays does not move in',c,one(h,'if (nslots) {','if (0) {'),o),
 ('no note of a set',c,h,one(o,'*s = x; wrote(s);','*s = x;',9)),
 ('no note of a push',c,h,one(o,'wrote(&b->d[b->used++])','b->used++')),
 ('a change in its place does not count as one',c,one(h,'c->v == v && !(touched >> (i & 63) & 1)','c->v == v'),o),
 ('no mark for what comes in',c,one(h,'if (c->marking) shade(c, x); *to = x','*to = x'),o),
 ('no mark for places that come in',c,one(h,'if (c->marking) shadePlaces(c, n->b);',''),o),
 ('no mark for bytes that come in',c,one(h,'else if (c->marking) shadeText(c, n);',''),o),
 ('new things have no mark',c,one(h,'if (c->marking) { setBit(c, g, i, c->cycle + 1); c->marked += size; }',''),o),
 ('the end of a long array has no marks',c,one(h,'if (e < b->used) later1(c, b, e);',''),o),
 ('marks begin without the cell',c,one(h,'c->step = c->since; shade(c, c->v);','c->step = c->since;'),o)]
lines=c.split('\n'); k=0
for n,l in enumerate(lines):
    if l.startswith('{ V t') and 'fresh' in l: k+=1; cases.append((f'no copy at all on way {k}','\n'.join(lines[:n]+[re.sub(r'fresh\d+\((x\d+)\)',r'\1',l)]+lines[n+1:]),h,o))
fresh=[m for m in re.finditer(r'fresh\d+\((x\d+|a\[\d+\]|t\w+)\)',c) if not c[max(0,m.start()-9):m.start()].endswith('static V ')]
for m in []: cases.append((f'no copy: {c[m.start()-30:m.end()]!r}',c[:m.start()]+m.group(1)+c[m.end():],h,o))
def run(i):
    name,c1,h1,o1=cases[i]; p,q=18400+2*i,18401+2*i; d=f'mut{i}'; subprocess.run(['mkdir','-p',d]); [open(f'{d}/{n}','w').write(x) for n,x in zip(('calls.h','tasks.h'),h1.split('\0'))]; open(d+'/own.h','w').write(o1); open(d+'/inbox.h','w').write(open('inbox.h').read()); open(d+'/num.h','w').write(open('num.h').read())
    for f in re.findall(r'#include "([^"]+)"',c1):
        if f not in ('own.h','tasks.h'): open(f'{d}/{f}','w').write(open(f).read())
    open(d+'/c.c','w').write(c1.replace('N(18391ull)',f'N({q}ull)'))
    # Marks in very small steps, in middle ones, and all at once: each finds other mistakes.
    gs=[subprocess.Popen(['./cc','-O1','-DCHECK','-DSLACK=0',f'-DMARKS={m}','-fno-strict-aliasing','-w','-o',f'{d}/c{m}',d+'/c.c']) for m in (2,40,100000)]
    for g in gs: g.wait()
    said=[]
    for m in (2,40,100000):
        b=subprocess.Popen(['sh','-c',f'{d}/c{m} 2>{d}/err & o=$!; sleep .2; timeout 40 python3 cells.py today.said {q} 7 6000 2>&1 | tail -1; kill $o 2>/dev/null; true'],stdout=subprocess.PIPE,text=True)
        x=b.communicate(timeout=150)[0].strip(); said.append('same' if x.endswith(' 0 differ') else 'FOUND' if x else 'nothing said')
    subprocess.run(['rm','-r',d]); return name,' '.join(said)
p=subprocess.Popen(['.lake/build/bin/celltoday'],stderr=subprocess.DEVNULL); time.sleep(.5); print(subprocess.run(['python3','cells.py','record','today.said=18391','7','6000'],capture_output=True,text=True).stdout); p.terminate(); p.wait()
with ThreadPoolExecutor(4) as e:
    for n,r in e.map(run,range(len(cases))): print(f'{r:24} {n}',flush=True)

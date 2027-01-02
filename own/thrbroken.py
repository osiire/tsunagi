"""Breaks what has to do with threads, in one place at a time. Does thr.py see it, or the checks in the program? Three at a time, each on cores of its own."""
import os, re, subprocess, sys, queue
from concurrent.futures import ThreadPoolExecutor
c=open('thr1.c').read(); h=open('calls.h').read()+'\0'+open('tasks.h').read(); o=open('own.h').read(); t=open('threads.h').read(); x=open('inbox.h').read(); act=open('act.c').read(); BOX=x
def one(s,a,b,n=-1):
    assert a in s,a; return s.replace(a,b,n)
cases=[('as it is',c,h,o,t),
 ('no lock of the cells',c,h,o,one(one(t,'lockAt(&groups[g].lock); locked','locked'),'locked = 0; unlockAt(&groups[g].lock);','locked = 0;')),
 ('places are taken again at once',c,h,o,one(t,'if (wait) return 1;','')),
 ('things brought back do not start the wait anew',c,one(h,' c->resting = 0; }',' }',1),o,t),
 ('things brought back get no mark',c,one(h,'if (c->marking) shade(c, x); *to = x','*to = x'),o,t),
 ('the lock is free before arrays are copied',re.sub(r'V x = apart\((.*?)\); UNLOCK\((\d+)\);',r'UNLOCK(\2); V x = apart(\1);',c),h,o,t),
 ('who waits for a cell does not look whether it has changed',c,h,o,one(t,'if (SEEN(t->mask) != t->seen)','if (0)')),
 ('nobody is told of a change',c,h,o,one(t,'if (!any) return;','return;')),
 ('mail does not wake',c,h,o,one(t,'if (__atomic_load_n(&s->asleep, __ATOMIC_SEQ_CST) &&','if (0 &&')),
 ('who goes to sleep does not look for mail',c,h,o,one(t,'if (__atomic_load_n(&s->mail, __ATOMIC_SEQ_CST)) ms = 0;','')),
 ('a task is taken though its news is on the way',c,h,o,one(t,'if (!on) return 1;','')),
 ('mail writes where the seat writes',c,h,o,t.replace('letter','why')),
 ('who has lost the seat goes on with it',c,h,o,one(t,'if (ours) rest(s, t); else post(t, REST);','rest(s, t); ours = 1;')),
 ('the task of a lost seat stays in its list',c,h,o,one(t,'forget(s, s->running); s->running = 0;','')),
 ('both write behind a text of a cell',c,h,one(one(o,'inCells(b) ? locked == 1 + groupOf[WHOSE(b)] :','inCells(b) ? 1 :'),'if (locked != 1 + groupOf[WHOSE(s)]) stop("a cell was changed without its lock");',''),t),
 ('constants without a lock',c,h,one(o,'#define ONCE pthread_mutex_lock(&once);\n#define ONCE_END pthread_mutex_unlock(&once);','#define ONCE\n#define ONCE_END'),t),
 ('a connection stays with the Epoll it had',c,h,o,one(t,'if (on && LOOK(f->seat) == s) return 0;','if (on) return 0;')),
 ('a connection counts as known only after Epoll knows it',c,h,o,one(one(t,'TELL(f->on, 1); struct','struct'),'return e1; } return 0;','return e1; } shake(); TELL(f->on, 1); return 0;')),
 ('what came in meanwhile is forgotten',c,h,o,one(t,'if (ready) later(s, t, READY);','')),
 ('nothing came, whatever Epoll says meanwhile',c,one(h,'__atomic_compare_exchange_n(&f->ev, &seen, seen & ~bit, 0, __ATOMIC_ACQ_REL, __ATOMIC_RELAXED);','__atomic_fetch_and(&f->ev, ~bit, __ATOMIC_ACQ_REL);'),o,t),
 ('no lock of an inbox',c,h,o,t,re.sub(r'(un)?lockAt\(&b->lock\);','',x)),
 ('who waits for a letter does not look whether one has come',c,h,o,one(t,'if (b->first) { unlockAt','if (0) { unlockAt'),x),
 ('nobody is told of a letter',c,h,o,t,one(x,'if (t) hasLetter(t);','')),
 ('a task is taken though its letter is on the way',c,h,o,one(t,'if (!on) return 1;   // As below.',''),x),
 ('whether it is closed is only looked at once',c,h,o,t,one(x,'if (b->used != used || b->count >= b->most) {','if (0) {')),
 ('what is open in a closed inbox stays open',c,h,o,t,one(x,'shut(h->fd);','(void)h;')),
 ('a letter is thrown away at once',c,h,o,t,one(x,'if (l->size) { l->live = 0; l->next = t->own; t->own = l; } else free(l);','free(l);')),
 ('a letter is not copied',c,h,o,t,one(x,'else l->root = moved(v, &at);','else l->root = v;')),
 ('ACTORS the last letter comes first',act,h,o,t,one(x,'if (b->last) b->last->next = l; else b->first = l; b->last = l;','l->next = b->first; b->first = l; if (!b->last) b->last = l;')),
 ('ACTORS an address is good for the next inbox too',act,h,o,t,x.replace('b->used != used','0')),
 ('ACTORS ready, though it may be nothing',act,one(h,'|| !LOOK(f->maybe)) return 1;','|| 1) return 1;'),o,t,x),
 ('ACTORS as it is',act,h,o,t,x),
 ('any lock is enough to write behind a text',c,h,one(o,'inCells(b) ? locked == 1 + groupOf[WHOSE(b)] :','inCells(b) ? locked != 0 :'),t),
 ('two functions use one cell with two locks',re.sub(r'LOCK\(0\); V r = wf_sum_run(.*?)UNLOCK\(0\)',r'LOCK(1); V r = wf_sum_run\1UNLOCK(1)',c),h,o,t),
 ('what one waits for in another group',one(c,'groupOf[5] = 5;','groupOf[5] = 6;'),h,o,t),
 ('marks with the lock of another group',c,h,o,one(t,'lock(groupOf[i]); if (!marks(i)) more &= ~(1ull << i); unlock(groupOf[i]);','lock(0); if (!marks(i)) more &= ~(1ull << i); unlock(0);')),
 ('what was written is kept for all threads in one place',c,h,one(o,'static OWN uint64_t touched; static OWN V **slots; static OWN size_t nslots, mslots;','static uint64_t touched; static V **slots; static size_t nslots, mslots;'),t),
 ('who waits is in the list of another group',c,h,o,one(t,'Task **waiters = &groups[g].waiters;','Task **waiters = &groups[0].waiters;')),
]
want=sys.argv[1:]; free=queue.Queue(); [free.put(x) for x in ((18391,'24 25'.split()),(18392,'26 27'.split()),(18393,'28 29'.split()))]
def try_(d,kind,flags,p,core):
    open(f'{d}/{kind}.c','w').write(open(f'{d}/c.c').read().replace('N(18391ull)',f'N({p}ull)'))
    g=subprocess.run(['taskset','-c',core,'./cc',*flags,'-fno-strict-aliasing','-w','-pthread','-o',f'{d}/{kind}',f'{d}/{kind}.c'],capture_output=True,text=True)
    if g.returncode: return 'NOT MADE '+g.stderr[:200]
    if ACT[d]:
        y=subprocess.run(['taskset','-c',core+',30,31','timeout','60','python3','actors.py',f'{d}/{kind}',str(p)],capture_output=True,text=True).stdout; return f"{kind}: "+('same' if sum(l.startswith('ok') for l in y.splitlines())==32 else 'FOUND ('+'; '.join(l[:40] for l in y.splitlines() if 'FAIL' in l and 'only the' not in l)[:90]+')')
    x=subprocess.run(['sh','-c',f'taskset -c {core} {d}/{kind} 2>{d}/{kind}.err & o=$!; sleep .7; taskset -c 30,31 timeout 30 python3 thr.py {p} 5 7 2 {storms(d)} 2>&1 | tail -1; sleep .2; ls /proc/$o/fd 2>/dev/null | wc -l > {d}/{kind}.open; kill $o 2>/dev/null; true'],capture_output=True,text=True,timeout=120).stdout.strip()
    e=open(f'{d}/{kind}.err',errors='replace').read(); w=e.count('WARNING'); own=[l for l in e.splitlines() if l.startswith('own:')]
    return f"{kind}: {'FOUND, race' if w else 'FOUND, '+own[0][:60] if own else 'NOTHING SAID '+e[:80] if 'answers' not in x else 'FOUND by the lines ('+x.split(' bad ')[-1][:70]+')' if not x.endswith(' 0 bad') else 'same' if int(open(f'{d}/{kind}.open').read() or 0)<=13 else 'FOUND, left open '+open(f'{d}/{kind}.open').read().strip()}"
ACT={}
# Cases that need one thing very often. Without this they are found now and then only.
STORM={4:'back',6:'hear',10:'hear',17:'pass',34:'enter'}
def storms(d): i=int(re.match(r'mut(\d+)p',d).group(1)); return STORM.get(i,'hear,enter,back,pass,,,')
def run(i):
    name,c1,h1,o1,t1,x1=(*cases[i],BOX)[:6]; p,(a,b)=free.get(); d=f"mut{i}p{p}"; os.makedirs(d,exist_ok=True); ACT[d]=name.startswith('ACTORS')
    try:
        for f,x in (('calls.h',h1.split('\0')[0]),('tasks.h',h1.split('\0')[1]),('own.h',o1),('threads.h',t1),('inbox.h',x1),('num.h',open('num.h').read()),('c.c',c1)): open(f'{d}/{f}','w').write(x)
        with ThreadPoolExecutor(2) as e:
            said=[e.submit(try_,d,'plain',['-O2','-DCHECK','-DSHAKE=6','-DSLACK=2000','-DMARKS=30'],p,a),e.submit(try_,d,'tsan',['-O1','-g','-DCHECK','-DSHAKE=50','-DSLACK=4000','-DMARKS=60','-fsanitize=thread'],p+3,b)]
            return name,'; '.join(x.result() for x in said)
    finally: subprocess.run(['rm','-r',d]); free.put((p,(a,b)))
l=[int(x) for x in want] or list(range(len(cases)))
with ThreadPoolExecutor(3) as e:
    for (n,r),i in zip(e.map(run,l),l): print(f'{i:2} {n}: {r}',flush=True)

"""callbroken.py build | 0 | 1: first all programs, then half of the mistakes in calls.h on purpose. HTTP beside the one of today (same.py, slow.py), and the program with threads (thr.py)."""
import os, subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor
H=open('calls.h').read()
M=[('as it is','typedef struct Seat Seat;','typedef struct Seat Seat;'),
 ('what was known of an old number stays','TELL(fds[fd].on, 0); TELL(fds[fd].ev, 0); TELL(fds[fd].maybe, 0);',''),
 ('a new client is not noted','note(tsunagi_linux_accept(fd))','tsunagi_linux_accept(fd)'),
 ('the end of a piece is given free','here.at = b->d + UP(k);','here.at = b->d;'),
 ('the piece is not where it was','if (at == (uint8_t *)b->b && UP(k) < most)','if (UP(k) < most)'),
 ('sends from the start again','call(fd, O(data), sent)','call(fd, O(data), 0)'),
 ('only one client each time','if (TAG(r)) TELL(f->maybe, 1); else if','if (TAG(r)) dry(f, seen, R); else if'),
 ('the end of a connection is forgotten','if (k < most && !(seen & HUP)) dry(f, seen, R);','if (k < most) dry(f, seen, R);'),
 ('a full piece counts as the last','if (k < most && !(seen & HUP)) dry(f, seen, R);','if (!(seen & HUP)) dry(f, seen, R);'),
 ('nothing can ever be sent in parts','if (sent && LOOK(f->on) && !(seen & W)) return notYet();','if (sent && LOOK(f->on)) return notYet();'),
 ('not ready counts as an error','ctor(0, 1, 0, (V[]){ N(EAGAIN) })','ctor(0, 1, 0, (V[]){ N(EPIPE) })'),
 ('what was filled is free after an error, and is used','if ((size_t)(here.at - at) < most + 256ul) { here.at = at;','if ((size_t)(here.at - at) < most + 256ul) { here.at = at - 64;'),
 ('errors and answers change places','return TAG(r) ? 0 : (int)U(FIELD(r, 0));','return TAG(r) ? 0 : 1;')]
San='-O0 -g -DCHECK -fsanitize=address,undefined -fno-sanitize=alignment -fno-strict-aliasing -w -pthread'.split()
def run(cmd,t): 
    try: p=subprocess.run(cmd,capture_output=True,timeout=t,text=True); return p.stdout.strip().split('\n')[-1][:400], p.stdout
    except subprocess.TimeoutExpired: return 'time','time'
P=(('http',18391,18410,1,'same'),('thr1',18391,18411,4,'thr'))
def build(j):
    k,(c,old,port,th,test)=j; port+=2*k; name,a,b=M[k]; assert H.count(a)==1,(name,H.count(a)); d=f'rnd/cb{k}{c}'; os.makedirs(d,exist_ok=True); open(f'{d}/calls.h','w').write(H.replace(a,b))
    for f in ('own.h','tasks.h','num.h','inbox.h','threads.h'): open(f'{d}/{f}','w').write(open(f).read())
    s=open(c+'.c').read(); assert f'N({old}ull)' in s; open(f'{d}/{c}.c','w').write(s.replace(f'N({old}ull)',f'N({port}ull)'))
    if os.path.exists(f'{d}/{c}'): os.remove(f'{d}/{c}')
    q=subprocess.run(['./cc',*San,f'-DTHREADS={th}','-I'+d,'-o',f'{d}/{c}',f'{d}/{c}.c'],capture_output=True,text=True); return '' if q.returncode==0 else f'{name}: {q.stderr[:600]}'
def one(k):
    name=M[k][0]; res=[]
    for (c,old,port,th,test) in P:
        port+=2*k; d=f'rnd/cb{k}{c}'
        p=subprocess.Popen([f'{d}/{c}'],stdout=subprocess.DEVNULL,stderr=open(f'{d}/{c}.err','w')); time.sleep(.7)
        if test=='same':
            r,_=run(['python3','same.py','18391',str(port),'400','5'],25); bad=' 0 differ' not in r
            if not bad: r,o=run(['python3','slow.py','18391',str(port)],25); bad=r=='time' or o.count('the same')<8 or 'DIFFERENT' in o
        else: r,_=run(['python3','thr.py',str(port),'3','7','1'],20); bad=' 0 bad' not in r
        dead=p.poll() is not None; p.kill(); p.wait(); e=open(f'{d}/{c}.err').read(); san='ERROR' in e or 'runtime error' in e
        res.append(f'{test}: '+('FOUND '+('ended ' if dead else '')+('sanitizer ' if san else '')+r[-90:] if bad or dead or san else 'nothing'))
    return f'{"found    " if any("FOUND" in r for r in res) else "NOT FOUND"} {name}: {res}'
if sys.argv[1]=='build':
    t=time.time()
    with ThreadPoolExecutor(8) as ex: print([x for x in ex.map(build,[(k,p) for p in P for k in range(len(M))]) if x], 'built in', int(time.time()-t), 's'); sys.exit()
with ThreadPoolExecutor(4) as ex:
    for l in ex.map(one,range(len(M))[int(sys.argv[1])::2]): print(l,flush=True)

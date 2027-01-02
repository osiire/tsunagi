"""keepbroken.py: a task that waits does not keep its numbers (they are only looked at again later). `huge` in thr.py must find it. In the program with the address sanitizer."""
import re, subprocess, time
s=open('thr1.c').read().replace('N(18391ull)','N(18396ull)')
def run(name,x):
    open('rnd/keep.c','w').write(x); subprocess.run(['./cc','-fno-strict-aliasing','-w','-I.','-pthread','-O1','-g','-DCHECK','-DSHAKE=20','-DSLACK=2000','-DMARKS=30','-DTHREADS=4','-fsanitize=address,undefined','-fno-sanitize=alignment','-o','rnd/keep','rnd/keep.c'],check=True)
    p=subprocess.Popen(['taskset','-c','24-27','rnd/keep'],stderr=open('rnd/keep.err','w')); time.sleep(.8)
    r=subprocess.run(['python3','thr.py','18396','4','5','2','huge'],capture_output=True,text=True,timeout=60).stdout.strip(); p.terminate(); p.wait()
    print(name,':',r[:200],'|',next((l[:150] for l in open('rnd/keep.err') if 'ERROR' in l or 'own:' in l),''))
run('as it is',s)
for v in ('now','all'):
    n=len(re.findall(rf'hold\(t, &t->v11_{v}\); ',s)); run(f'{v} not kept in {n} places',re.sub(rf'hold\(t, &t->v11_{v}\); ','',s))

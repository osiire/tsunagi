"""Take one copy away at a time from gz.c, and see whether the checks find it"""
import re, subprocess, hashlib
from concurrent.futures import ThreadPoolExecutor
s=open('gz.c').read(); sites=[m for m in re.finditer(r'= (.*?)(fresh\d+\((x\d+)\))',s)]; sites=[m for m in re.finditer(r'fresh\d+\((x\d+)\)',s) if 'V x)' not in m.group(0) ]
sites=[m for m in sites if not s[max(0,m.start()-9):m.start()].endswith('static V ')]
good=open('2.out','rb').read(); data=open('gz.in','rb').read()
def one(i):
    m=sites[i]; c=s[:m.start()]+m.group(1)+s[m.end():]; line=s[s.rfind('\n',0,m.start())+1:s.find('\n',m.end())]
    open(f'mu{i}.c','w').write(open('gzmany.c').read().replace('"gz.c"',f'"mug{i}.c"')); open(f'mug{i}.c','w').write(c)
    subprocess.run(['./cc','-O1','-DCHECK','-fno-strict-aliasing','-w','-o',f'mu{i}',f'mu{i}.c'],check=True)
    r=subprocess.run([f'./mu{i}'],input=data,capture_output=True,timeout=60); subprocess.run(['rm',f'mu{i}',f'mu{i}.c',f'mug{i}.c'])
    return i,('stopped' if r.returncode else 'other bytes' if r.stdout!=good else 'NOT SEEN'),line.strip()[:170]
with ThreadPoolExecutor(4) as e:
    for x in e.map(one,range(len(sites))): print(*x)

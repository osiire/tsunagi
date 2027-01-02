"""realbroken.py [CASE...]: files and signals broken on purpose. Do the tests of today find it?"""
import os, re, subprocess, sys
f = open(os.path.expanduser('~/projs/tsunagi-ownership/Tsunagi/Linux/sys.c')).read() + '\0' + open('calls.h').read(); t = open('tasks.h').read()
cases = [('as it is', '', '', 'store', 'asan'),
 ('written at the beginning', 'left < 1u << 30 ? left : 1u << 30, offset)', 'left < 1u << 30 ? left : 1u << 30, 0)', 'store', 'asan'),
 ('the new file does not take the place', 'return number(rename((char *)lean_sarray_cptr(old), (char *)lean_sarray_cptr(new)));', 'return number(0);', 'store', 'asan'),
 ('nothing is closed', 'TELL(fds[fd].on, 0); return RES(tsunagi_linux_close(fd));', 'TELL(fds[fd].on, 0); return RES(number(0));', 'metrics', 'asan'),
 ('SIGTERM is not heard', 'sigaction(SIGTERM, &a, NULL);', '', 'store', 'asan'),
 ('what a file gave is one byte less', 'lean_sarray_set_size(buffer, n);', 'lean_sarray_set_size(buffer, n ? n - 1 : 0);', 'store', 'asan'),
 ('a size is half of it', 'lean_ctor_set(pair, 1, lean_uint64_to_nat(s.st_size));', 'lean_ctor_set(pair, 1, lean_uint64_to_nat(s.st_size / 2));', 'store', 'asan'),
 ('the time is in seconds', 't.tv_sec * 1000 + t.tv_nsec / 1000000));', 't.tv_sec));', 'metrics', 'asan'),
 ('what was filled lies in one place for all', 'Buf *b = b0;', '', 'metrics', 'tsan'),
]
cases = [c for c in cases if c[1] != 'Buf *b = b0;']
own = open('own.h').read(); F = {'asan': '-fsanitize=address,undefined -fno-sanitize=alignment', 'asan2': '-fsanitize=address,undefined -fno-sanitize=alignment', 'tsan': '-fsanitize=thread'}
def build(i):
    name, a, b, test, san = cases[i]; d = f'thr/broken{i}'; os.makedirs(d, exist_ok=True); o = own; g = f
    if a in own and a: assert own.count(a) == 1; o = own.replace(a, b)
    elif a: assert f.count(a) == 1, name; g = f.replace(a, b)
    for n, x in (*zip(('sys.c', 'calls.h'), g.split('\0')), ('own.h', o), ('tasks.h', t), ('inbox.h', open('inbox.h').read()), ('num.h', open('num.h').read()), ('threads.h', open('threads.h').read())): open(f'{d}/{n}', 'w').write(x)
    prog = 'store' if test == 'store' else 'measured'; open(f'{d}/p.c', 'w').write(open(prog + '.c').read())
    c = subprocess.run(f'./cc -fno-strict-aliasing -w -I{d} -pthread -O1 -g -DCHECK -DTHREADS=4 {F[san]} -o {d}/p {d}/p.c', shell=True, capture_output=True, text=True)
    return c.stderr[:300] if c.returncode else ''
from concurrent.futures import ThreadPoolExecutor
want = [int(x) for x in sys.argv[1:]] or range(len(cases))
with ThreadPoolExecutor(6) as ex: made = list(ex.map(build, want))
# One after the other: the tests have fixed ports.
for i, said in zip(want, made):
    name, a, b, test, san = cases[i]; d = f'thr/broken{i}'
    if said: print(i, name, 'does not build', said); continue
    log = os.path.abspath(d + '/log'); [os.remove(f'{d}/{x}') for x in os.listdir(d) if x.startswith('log')]
    e = dict(os.environ, ASAN_OPTIONS=f'detect_leaks=0:log_path={log}', UBSAN_OPTIONS=f'log_path={log}', TSAN_OPTIONS=f'log_path={log}')
    try: r = subprocess.run([sys.executable, '-B', 'realtest.py', test, d + '/p', '18235' if test == 'store' else '18298'], env=e, capture_output=True, text=True, timeout=40); out = r.stdout + r.stderr
    except subprocess.TimeoutExpired as x: out = 'FAIL timeout'
    l = [open(f'{d}/{x}').read() for x in os.listdir(d) if x.startswith('log')]; bad = [x for x in out.splitlines() if x.startswith('FAIL') or 'Error' in x]
    print(i, name + ':', 'same' if not l and not bad else 'FOUND', (bad or [''])[0][:110], (re.findall(r'(?:SUMMARY|WARNING|ERROR).*', l[0]) or [l[0]])[0][:110] if l else '', flush=True)

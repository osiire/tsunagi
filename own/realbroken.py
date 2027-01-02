"""realbroken.py [CASE...]: files and signals broken on purpose. Do the tests of today find it?"""
import os, re, subprocess, sys
f = open('files.h').read(); t = open('tasks.h').read()
cases = [('as it is', '', '', 'store', 'asan'),
 ('the file grows while it is read: a small room at first', 'Buf *b = buffer((uint64_t)s.st_size + 1);', 'Buf *b = buffer((uint64_t)s.st_size / 9 + 1);', 'store', 'asan'),
 ('the same, and no more room is made', 'Buf *b = buffer((uint64_t)s.st_size + 1);', 'Buf *b = buffer((uint64_t)s.st_size / 9 + 1); if (1) { b->used = read(fd, b->d, b->cap); *data = view(b->d, b->used, b); close(fd); return 0; }', 'store', 'asan'),
 ('written at the beginning', ': 1u << 30, at + i)', ': 1u << 30, i)', 'store', 'asan'),
 ('the new file does not take the place', 'if (rename(new, old)) return errno;', '', 'store', 'asan'),
 ('a file that fails is not closed', 'close(here_); return e;', 'return e;', 'store', 'asan'),
 ('SIGHUP is SIGTERM', ': c == SIGHUP', ': 0', 'store', 'asan'),
 ('signals are not heard', 'sigaction(SIGTERM, &a, 0);', '', 'store', 'asan'),
 ('open things are counted wrong', '*open_ = s.st_size;', '*open_ = s.st_size - 1;', 'metrics', 'asan'),
 ('memory in pages', '*used = u * 4096;', '*used = u;', 'metrics', 'asan'),
 ('a race in usage', '  char b[256]; ssize_t k = read(fd, b, sizeof b - 1);', '  static char b[256]; ssize_t k = read(fd, b, sizeof b - 1);', 'metrics', 'tsan'),
 ('a thing of the list read after its end', 'for (uint64_t i = 0; i < n; i++) b->d[i] = N(B(a)->d[i]);', 'for (uint64_t i = 0; i < n; i++) b->d[i] = N(B(a)->d[i + 1]);', 'metrics', 'asan')]
own = open('own.h').read(); F = {'asan': '-fsanitize=address,undefined -fno-sanitize=alignment', 'asan2': '-fsanitize=address,undefined -fno-sanitize=alignment', 'tsan': '-fsanitize=thread'}
for i in [int(x) for x in sys.argv[1:]] or range(len(cases)):
    name, a, b, test, san = cases[i]; d = f'thr/broken{i}'; os.makedirs(d, exist_ok=True); o = own; g = f
    if a in own and a: assert own.count(a) == 1; o = own.replace(a, b)
    elif a: assert f.count(a) == 1, name; g = f.replace(a, b)
    for n, x in (('files.h', g), ('own.h', o), ('tasks.h', t), ('inbox.h', open('inbox.h').read()), ('num.h', open('num.h').read()), ('threads.h', open('threads.h').read())): open(f'{d}/{n}', 'w').write(x)
    prog = 'store' if test == 'store' else 'measured'; open(f'{d}/p.c', 'w').write(open(prog + '.c').read())
    c = subprocess.run(f'./cc -fno-strict-aliasing -w -I{d} -pthread -O1 -g -DCHECK -DTHREADS=4 {F[san]} -o {d}/p {d}/p.c', shell=True, capture_output=True, text=True)
    if c.returncode: print(i, name, 'does not build', c.stderr[:300]); continue
    log = os.path.abspath(d + '/log'); [os.remove(f'{d}/{x}') for x in os.listdir(d) if x.startswith('log')]
    e = dict(os.environ, ASAN_OPTIONS=f'detect_leaks=0:log_path={log}', UBSAN_OPTIONS=f'log_path={log}', TSAN_OPTIONS=f'log_path={log}')
    try: r = subprocess.run([sys.executable, '-B', 'realtest.py', test, d + '/p', '18235' if test == 'store' else '18298'], env=e, capture_output=True, text=True, timeout=40); out = r.stdout + r.stderr
    except subprocess.TimeoutExpired as x: out = 'FAIL timeout'
    l = [open(f'{d}/{x}').read() for x in os.listdir(d) if x.startswith('log')]; bad = [x for x in out.splitlines() if x.startswith('FAIL') or 'Error' in x]
    print(i, name + ':', 'same' if not l and not bad else 'FOUND', (bad or [''])[0][:110], (re.findall(r'(?:SUMMARY|WARNING|ERROR).*', l[0]) or [l[0]])[0][:110] if l else '', flush=True)

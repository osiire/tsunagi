"""storesame.py A B SEEDS: two programs of Store get the same lines, one client and the same pieces. Same answers, and the same bytes in the file, also after a restart and after it was written anew. With strace, what they ask of the disk."""
import os, random, signal, socket, subprocess, sys, tempfile, time, re
PAUSE = bool(os.environ.get('PAUSE'))  # what arrives together is then the same each time, and so must be every byte
def lines(r):
    names = [r.choice(['a', 'ü', '日本', 'x' * r.randrange(1, 90)]) + str(r.randrange(60)) for _ in range(80)]; l = []
    for _ in range(3000):
        x = r.choice(names); k = r.random()
        l.append(f'get {x}' if k < .3 else f'del {x}' if k < .4 else 'count' if k < .45 else r.choice(['', 'set', 'set a', 'get', 'get a b', 'nonsense', ' ', 'del  a', '\0']) if k < .5 else f'set {x} ' + r.choice(['', 'y z  w', 'ö' * r.randrange(300), 'q' * r.randrange(1, 4000)]))
    return [x.encode() + b'\n' for x in l]
def table(b):
    """What the records of a file come to: the moment in which it is written anew depends on what arrives together."""
    t = {}; i = 0
    while i < len(b):
        n, m = int.from_bytes(b[i + 4:i + 8], 'little'), int.from_bytes(b[i + 8:i + 12], 'little'); e = i + 12 + n + max(m, 1) - 1; h = 2166136261
        for c in b[i + 4:e] if i < 20000 else b'': h = ((h ^ c) * 16777619) & 0xffffffff
        assert e <= len(b) and (i >= 20000 or h == int.from_bytes(b[i:i + 4], 'little')); x = b[i + 12:i + 12 + n]; t[x] = b[i + 12 + n:e]; i = e
        if not m: del t[x]
    return sorted(t.items())
def talk(exe, seed, trace):
    r = random.Random(seed); out = []; d = tempfile.TemporaryDirectory(dir='.'); log = os.path.abspath(f'{d.name}/trace'); calls = []
    for turn in range(3):
        p = subprocess.Popen((['strace', '-f', '-y', '-e', 'trace=openat2,fsync,fdatasync,rename,renameat2,ftruncate,flock,unlink,unlinkat', '-o', log] if trace else []) + [os.path.abspath(exe)], cwd=d.name, stderr=subprocess.DEVNULL)
        for _ in range(300):
            try: s = socket.create_connection(('127.0.0.1', 18235)); break
            except OSError: time.sleep(.01)
        s.settimeout(20); f = s.makefile('rb'); l = lines(r)
        if turn == 2: l = l[:200] + ([b'set \xff\n'] if PAUSE else [])
        i = 0
        while i < len(l):
            k = r.choice([1, 1, 3]) if turn == 0 else r.choice([1, 1, 3, 10 if PAUSE else 200]); q = b''.join(l[i:i + k]); c = 0 if turn == 0 else r.randrange(len(q) + 1); s.sendall(q[:c]); time.sleep(.004 if PAUSE and c else 0); s.sendall(q[c:])
            try: out.append([f.readline() for _ in l[i:i + k]])
            except OSError: out.append('gone')
            i += k
        if turn == 2 and not PAUSE: s.sendall(b'set \xff\n'); out.append(f.readline())
        s.close(); pid = p.pid if not trace else int(subprocess.run(['pgrep', '-P', str(p.pid)], capture_output=True, text=True).stdout.split()[0]); os.kill(pid, signal.SIGTERM); p.wait()
        b = open(d.name + '/.store', 'rb').read(); out.append(b if turn == 0 or PAUSE else table(b)); out.append(sorted(x for x in os.listdir(d.name) if x != 'trace'))
        if trace:
            t = [re.sub(r'\.[0-9a-f]{8}\.new', '.N.new', re.sub(r'<[^>]*/([^/>]*)>', r'<\1>', re.sub(r'^\d+ +', '', x))) for x in open(log) if 'store' in x or '"."' in x or 'sync' in x]
            t = [re.sub(r'<tmp\w*>', '<DIR>', re.sub(r'\b\d+<', '<', re.sub(r'= \d+(?=<)', '= ', re.sub(r', 24\)', ')', x)))).strip() for x in t if 'resumed' not in x]; calls += t
    return out, calls
A, B = sys.argv[1:3]; seeds = [int(x) for x in sys.argv[3:]]; bad = 0
for n, seed in enumerate(seeds):
    a, b = talk(A, seed, False), talk(B, seed, False); same = a[0] == b[0]; bad += not same
    if not same: print('seed', seed, 'differs', next((x[:200] if isinstance(x, bytes) else x, y[:200] if isinstance(y, bytes) else y) for x, y in zip(a[0], b[0]) if x != y))
print(len(seeds), 'seeds,', sum(len(x) for x in a[0] if isinstance(x, bytes)), 'bytes of files in the last,', bad, 'differ')
if seeds[0] >= 100:
    a, b = (talk(x, 1, True) for x in (A, B)); pat = lambda c: sorted(set(c)); print('answers under strace the same:', a[0] == b[0]); print('what is asked of the disk, new:'); print('\n'.join(pat(a[1]))); print('only one of them:', set(a[1]) ^ set(b[1]))
    i = next((k for k, x in enumerate(a[1]) if '.N.new' in x), None); j = next((k for k, x in enumerate(b[1]) if '.N.new' in x), None); print('around the file written anew, in order, the same:', a[1][i:i + 6] == b[1][j:j + 6], *a[1][i:i + 6], sep='\n  ')

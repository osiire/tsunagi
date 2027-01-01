"""nestcost.py NAME PORT PID N: a table of N groups, each with an array and a table of arrays of its own, then single changes in those. The time of the program itself for each."""
import glob, random, socket, sys, time
name, port, pid, n = sys.argv[1], int(sys.argv[2]), sys.argv[3], int(sys.argv[4]); r = random.Random(5)
s = socket.create_connection(('127.0.0.1', port)); s.setsockopt(6, 1, 1)
def ask(l):
    s.sendall(l); d = s.recv(65536)
    while d[-1:] != b'\n': d += s.recv(65536)
def cpu(): return sum(int(open(f).read().split()[0]) for f in glob.glob(f'/proc/{pid}/task/*/schedstat'))
def rss(): return next(int(l.split()[1]) // 1024 for l in open(f'/proc/{pid}/status') if l.startswith('VmRSS'))
t = time.time()
for i in range(n): ask(b'ghit g%d x %d' % (i, i))
fill = time.time() - t
def rounds(f, k=15000):
    a = cpu(); w = []
    for _ in range(k): x = f(); t = time.perf_counter(); ask(x); w.append(time.perf_counter() - t)
    w.sort(); return (cpu() - a) / k / 1000, w[-1] * 1e6
base = rounds(lambda: b'nonsense'); hit = rounds(lambda: b'ghit g%d x %d' % (r.randrange(n), r.randrange(99)))
ask(b'nadd 1'); ask(b'nset 1 0 5'); row = rounds(lambda: b'nset 1 1 %d' % r.randrange(999))
print(f'{name:6} {n:7} groups: ' + ', '.join(f'{x} {c:.1f} us of the program, longest wait {m:.0f} us' for x, (c, m) in (('nothing', base), ('group', hit), ('row in rows', row))) + f', {rss()} MB, filled in {fill:.1f} s')

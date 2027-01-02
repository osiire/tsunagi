"""cells.py A B SEED LINES: A is a port or the file that `record` has written (A B: record FILE=PORT). the same lines to both programs, over several connections in turn. All answers must be the same."""
import pickle, random, socket, sys, time
# B as FILE=PORT: what the program at the port answers is written down. A as a file: compared with what was written down.
a, b = sys.argv[1:3]; seed, n = int(sys.argv[3]), int(sys.argv[4]); into = None; old = None
if a == 'record': into, b = b.split('='); a = b
elif not a.isdigit(): old = iter(pickle.load(open(a, 'rb')))
b = int(b); said = []; r = random.Random(seed); CONNS = 6
def dial(p):
    s = socket.create_connection(('127.0.0.1', p)); s.settimeout(20); return s
def line(s):
    d = b''
    while not d.endswith(b'\n'):
        x = s.recv(1 << 20)
        if not x: return d + b'<end>'
        d += x
    return d
cs = [(dial(b),) if old or into else (dial(int(a)), dial(b)) for _ in range(CONNS)]
word = lambda: ''.join(r.choice('abcdefgh') for _ in range(r.choice((1, 2, 3, 12, 200))))
def nest():
    i=r.choice((0,1,1,2,r.randrange(9))); v=str(r.choice((0,1,7,2**40, 2**62-1, 2**62, 2**64+5, 3**r.randrange(200), r.randrange(10**6)))); g=r.choice('abcdefgh')
    return r.choice((f'nset {i} {r.randrange(5)} {v}', f'nset {i} {r.randrange(5)} {v}', f'npush {i} {v}', f'npush {i} {v}', f'nadd {v}', f'nlong {i}', f'nswap {r.randrange(9)}', f'ntwin {r.randrange(4)}', 'ncut' if r.random() < .3 else 'nall',
        f'ghit {g} {word()} {v}', f'ghit {g} {r.choice("xyz")} {v}', f'ghit {g} {r.choice("xyz")} {v}', f'gdel {g}', f'gtake {g} {r.randrange(4)}', f'ggive {g}'))
def change():
    if r.random() < .35: return nest()
    if r.random() < .3: return r.choice((f'wpush {word()}', f'wpush {word()}', f'wpush {word()}', f'wset {r.randrange(60)} {word()}', f'wset {r.randrange(60)} {word()}', 'wpop', 'wgrow', f'wadd {r.randrange(900)} {word()}', f'wadd {r.choice((1, 290, 291, 292))} {word()[:3]}', f'wadd {r.choice((1, 290, 291, 292))} {word()[:3]}', f'wset {r.randrange(2000)} {word()}', f'wswap {r.randrange(60)}'))
    k = r.random(); v = str(r.choice((0, 1, 7, 2**40, 2**62-1, 2**62, 2**64+5, 3**r.randrange(200), r.randrange(10**6))))
    if k < .30: return f'set {word()[:r.choice((1, 2, 3))]} {word()}'
    if k < .38: return f'del {word()[:2]}'
    if k < .50: return f'row {r.randrange(99)} {v}'
    if k < .62: return f'push {v}'
    if k < .67: return 'pop'
    if k < .73: return f'name {word()}'
    if k < .76: return 'short'
    if k < .86: return f'mix {r.randrange(9)} {v}'
    if k < .90: return r.choice(('twin', 'twin2'))
    if k < .94: return f'twin1 {v}'
    if k < .98: return 'hand'
    return 'clear' if r.random() < .15 else 'nonsense'
seen = differ = olds = 0
def both(c, l):
    for s in cs[c]: s.sendall(l.encode())
def check(c, l):
    global seen, differ
    y = line(cs[c][-1]); x = y if into else next(old) if old else line(cs[c][0]); said.append(y); seen += 1
    if x != y:
        differ += 1
        if differ < 4: print('DIFFERS', l[:60], x[:300], y[:300], sep='\n  ')
for i in range(n):
    c = r.randrange(CONNS); k = r.random()
    if k < .02:
        # Meanwhile another one changes the same cells.
        l = f'{r.choice(("old", "oldrow"))} {r.choice((r.randrange(1000), 2**64, 7**90))}'; both(c, l); time.sleep(.0007); olds += 1
        for _ in range(r.randrange(4)):
            d = (c + 1 + r.randrange(CONNS - 1)) % CONNS; m = change(); both(d, m); check(d, m)
        check(c, l)
    else:
        l = 'wall' if k < .05 else 'nall' if k < .11 else 'all' if k < .2 else f'get {word()[:2]}' if k < .3 else change()
        both(c, l); check(c, l)
both(0, 'all'); check(0, 'all')
if into: pickle.dump(said, open(into, 'wb'))
print(f'seed {seed}: {seen} answers, {olds} with others in between, {differ} differ'); sys.exit(differ > 0)

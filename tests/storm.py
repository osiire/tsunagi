#!/usr/bin/env python3
"""storm.py PORT [SECONDS [SEED [STORMS]]]: many at once change the same cells in `boost/Storm.lean`, and everything that somebody reads must be whole. Nobody may wait for ever. In between come storms, the same thing again and again: some mistakes show hardly ever without.
With `BOOST=1` the sanitizers can look on: `BOOST_FLAGS="-O1 -g -fsanitize=thread -DCHECK -DSHAKE=50 -DSLACK=4000 -DMARKS=60"`. SHAKE puts short waits where another thread could come in between."""
import build, multiprocessing, random, socket, subprocess, sys, tempfile, time
port = int(sys.argv[1]); secs = float(sys.argv[2]) if len(sys.argv) > 2 else 8; seed = int(sys.argv[3]) if len(sys.argv) > 3 else 1
STORMS = sys.argv[4].split(',') if len(sys.argv) > 4 else ['hear', 'enter', 'back', 'pass', 'huge', '', '', '']
def dial():
    s = socket.create_connection(('127.0.0.1', port)); s.settimeout(8); return s.makefile('rwb', buffering=0)
def work(k, q):
    r = random.Random(seed * 100 + k); cs = [dial() for _ in range(16)]; end = time.time() + secs; asked = 0; bad = []
    def say(c, l): c.write(l.encode() + b'\n')
    def hear(c): return c.readline().decode().strip()
    plain = lambda: r.choice((lambda: f'move {r.randrange(64)} {r.randrange(64)} {r.randrange(300)}',) * 4 + (lambda: 'cross',) * 2 + (lambda: f'huge {r.randrange(16)} {r.choice((0, 1, 5, 10**9, 10**30, r.randrange(10**60)))}',) * 2 + (lambda: f'crossed {r.choice((0, 1, 20, 300))}',) + (lambda: 'sum',) * 3 + (lambda: 'bank',) * 2 + (lambda: f'put {r.randrange(5000)} {r.randrange(10**6)}',) * 4
        + (lambda: f'get {r.randrange(50)}', lambda: f'add {r.randrange(10**6)}', lambda: f'add {r.randrange(10**6)}', lambda: f'texts {r.choice((1, 20, 300, 2000))}', lambda: f'back {r.choice((1, 20, 300, 2000))}', lambda: f'table {r.choice((1, 20, 300, 2000))}', lambda: f'enter {r.randrange(3)}', lambda: f'mail {r.randrange(9)}', lambda: f'mail {r.randrange(9)}', lambda: f'drop {r.randrange(1, 9)}', 'lend'.__str__, 'lend'.__str__, lambda: f'grow {r.randrange(99)}', lambda: f'behind {r.randrange(99)}', lambda: f'behind {r.randrange(99)}', lambda: f'const {r.randrange(3000)}'))()
    try:
        while time.time() < end:
            r.shuffle(cs); left = list(cs); wait = []
            if r.random() < .5:
                # A letter comes just when the time is over, again and again.
                for _ in range(4):
                    for c in cs[:6]: say(c, f'race {r.randrange(100, 400)}')
                    for c in cs[:6]:
                        x = hear(c); asked += 1
                        if x != 'ok': bad.append(('race', x[:80]))
            # The same thing again and again, as each of them is rare in between all others.
            storm = r.choice(STORMS)
            if storm == 'hear':
                # Who begins to wait, and who changes what they wait for, at the same moment.
                for _ in range(12):
                    l = cs[:4]
                    for c in l: say(c, 'news')
                    n = [hear(c) for c in l]
                    for c, x in zip(l, n): say(c, f'hear {x}')
                    say(cs[5], 'tell')
                    for c in l + [cs[5]]:
                        x = hear(c); asked += 1
                        if not x.isdigit(): bad.append(('hear, storm', x[:80]))
            elif storm == 'enter':
                # Only three are inside at a time, and all others wait.
                for _ in range(3):
                    for c in cs: say(c, f'enter {r.randrange(2)}')
                    for c in cs:
                        x = hear(c); asked += 1
                        if x != 'ok': bad.append(('enter, storm', x[:80]))
            elif storm == 'back':
                # What was read long ago comes back, while much else comes in.
                for _ in range(6):
                    for c in cs[:5]: say(c, f'back {r.choice((20, 100, 300))}')
                    for c in cs[5:]: say(c, f'add {r.randrange(10**6)}')
                    for c in cs:
                        x = hear(c); asked += 1
                        if x != 'ok': bad.append(('back, storm', x[:80]))
                    say(cs[0], 'texts 1'); x = hear(cs[0]); asked += 1
                    if x != 'ok': bad.append(('texts, storm', x[:80]))
            elif storm == 'huge':
                # Numbers that do not fit into a word come and go in the same places.
                for _ in range(6):
                    for c in cs: say(c, f'huge {r.randrange(3)} {r.randrange(10**r.choice((1, 20, 90)))}')
                    for c in cs:
                        x = hear(c); asked += 1
                        if x != 'ok': bad.append(('huge, storm', x[:80]))
            elif storm == 'pass':
                # Many connections go to another task, and the next line comes just then.
                l = [dial() for _ in range(12)]
                for c in l: say(c, 'pass')
                for c in l:
                    for _ in range(3):
                        x = hear(c); asked += 1
                        if x != 'ok': bad.append(('pass, storm', x[:80]))
                        say(c, 'sum')
                    x = hear(c); c.close()
            if r.random() < .3:
                # The time is over just when what one waits for is there.
                l = cs[:5]; [say(c, 'takeby 1') for c in l]; time.sleep(r.random() * .0015); [say(c, 'send 77') for c in cs[5:10]]
                for c in l + cs[5:10]:
                    x = hear(c); asked += 1
                    if x == 'late': say(c, 'take'); x = hear(c)
                    if x != 'ok': bad.append(('takeby 1, all at once', x[:80]))
            def one(l, want): c = left.pop(); say(c, l); wait.append((c, l, want))
            for _ in range(r.randrange(3)): one('take', 'ok'); one(f'send {r.randrange(10**6)}', 'ok')
            if r.random() < .2: n = r.randrange(1, 4); one(f'many {n}', 'ok'); [one('take', 'ok') for _ in range(n)]
            if r.random() < .2: one(f'takeby {r.randrange(4)}', 'by')
            if r.random() < .3:
                c = left.pop(); say(c, 'news'); n = hear(c); wait.append((c, 'hear', 'number')); say(c, f'hear {n}'); one('tell', 'number')
            if r.random() < .5:
                # It has calculated so long that it has lost its seat. The next line comes just when it looks for one.
                for l in ('burn 1500', 'sum') * 3:
                    say(cs[0], l); x = hear(cs[0]); asked += 1
                    if x != 'ok': bad.append((l + ' after burn', x[:80]))
            if r.random() < .3:
                # The end comes just when somebody without a seat has read the last line.
                c = dial(); say(c, 'sum'); hear(c); time.sleep(.001); say(c, 'burn 1200'); time.sleep(.002); say(c, 'x'); x = hear(c); c._sock.shutdown(socket.SHUT_WR) if hasattr(c, '_sock') else c.raw._sock.shutdown(socket.SHUT_WR); y = b''.join(iter(lambda: c.read(99), b'')); asked += 1
                if (x, y) not in (('ok', b'ok\n'), ('ok', b'')): bad.append(('the end after burn', x[:80], y[:80]))
            if r.random() < .3:
                # The connection comes back, or is closed if it comes too late.
                c = dial(); say(c, 'sum'); hear(c); say(c, f'lose {r.randrange(2)}'); x = hear(c); asked += 1
                if x not in ('ok', ''): bad.append(('lose', x[:80]))
                c.close()
            if r.random() < .3:
                # Another task goes on with the connection.
                c = dial()
                for l in ('sum', 'pass', 'sum', 'sum', 'sum'):
                    say(c, l); x = hear(c); asked += 1
                    if x != 'ok': bad.append((l + ' after pass', x[:80]))
                c.close()
            if r.random() < .2:
                # Something comes over the connection in place of news.
                c = left.pop(); say(c, f'hear {10**9}'); time.sleep(.02); say(c, 'x'); wait.append((c, 'hear or', 'ok')); wait.append((c, 'x', 'ok'))
            while left: l = plain(); one(l, '64000' if l == 'bank' else 'const' if l[:5] == 'const' else 'ok')
            r.shuffle(wait) if all(w[1] not in ('hear or', 'x') for w in wait) else None
            wait.sort(key=lambda w: w[2] != 'by')   # What it took is given back at once, as others wait for it.
            for c, l, want in wait:
                x = hear(c); asked += 1
                if want == 'by': 
                    if x == 'ok': say(c, 'send 5'); hear(c)
                    good = x in ('ok', 'late')
                elif want == 'number': good = x.isdigit()
                elif want == 'const': good = x.startswith('3000 ')
                else: good = x == want
                if not good: bad.append((l, x[:80]))
    except Exception as e: bad.append((repr(e), [(w[1]) for w in wait][:16]))
    q.put((asked, bad[:3], len(bad)))
if __name__ == '__main__':
    with tempfile.TemporaryDirectory() as d:
        ok, out = build.build(d, 'storm', open(build.ROOT + '/tests/boost/Storm.lean').read().replace('PORT', str(port)), '')
        if not ok: print('FAIL builds', out[-3000:]); sys.exit(1)
        err = open(d + '/err', 'w+'); p = subprocess.Popen([d + '/storm'], stderr=err)
        try:
            build.listens(port, p)
            q = multiprocessing.Queue(); ps = [multiprocessing.Process(target=work, args=(k, q)) for k in range(2)]; [x.start() for x in ps]; l = [q.get() for _ in ps]; [x.join() for x in ps]
            asked, wrong, alive = sum(x[0] for x in l), sum(x[2] for x in l), p.poll() is None
        finally: p.kill(); p.wait()
        err.seek(0); said = err.read(); ok = asked > 500 and not wrong and alive and not said
        print(('ok   ' if ok else 'FAIL ') + f'{asked} answers, {wrong} wrong', *([] if ok else [[b for x in l for b in x[1]][:3], 'alive' if alive else p.returncode, said[:3000]]))
        print('pass' if ok else 'FAILED'); sys.exit(not ok)

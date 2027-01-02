"""slow.py PORT_A PORT_B: clients that read slowly, with a small window, so that Linux takes only a part each time. All bytes must be the same."""
import re, socket, sys, time
def talk(port, path, k, nap):
    s = socket.socket(); s.setsockopt(socket.SOL_SOCKET, socket.SO_RCVBUF, 4096); s.connect(('127.0.0.1', port)); s.settimeout(20)
    s.sendall((f'GET {path} HTTP/1.1\r\nHost: a\r\n\r\n' * k).encode()); s.shutdown(socket.SHUT_WR); time.sleep(.3); out = b''
    while d := s.recv(60000): out += d; time.sleep(nap)
    return re.sub(rb'Date: [^\r]*', b'Date:', out)
for path, k, nap in (('/huge', 1, .001), ('/huge', 3, 0), ('/long', 40, .0005), ('/long', 400, 0), ('/plain', 5000, 0)):
    x, y = (talk(int(p), path, k, nap) for p in sys.argv[1:3]); print(path, k, len(x), 'the same' if x == y else f'DIFFERENT {len(y)}', flush=True)

# More at once than one call to Linux takes, and then nothing: no end that would wake the program.
def burst(port, k):
    s = socket.socket(); s.connect(('127.0.0.1', port)); s.settimeout(5); out = b''; q = b'GET /plain HTTP/1.1\r\nHost: a\r\n\r\n'
    import threading; t = threading.Thread(target=lambda: s.sendall(q * k)); t.start()
    try:
        while out.count(b'hello, world') < k: out += s.recv(1 << 20)
    except TimeoutError: pass
    t.join(); s.close(); return out.count(b'hello, world')
for k in (2100, 4300, 20000): a, b = (burst(int(p), k) for p in sys.argv[1:3]); print('burst', k, a, 'the same' if a == b == k else f'DIFFERENT {b}', flush=True)

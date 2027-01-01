"""late2.py PORT BURNING: some calculate for about 1 s each. How long do others wait for an answer meanwhile?"""
import socket, sys, time
def dial(): s = socket.create_connection(('127.0.0.1', int(sys.argv[1]))); s.settimeout(60); return s.makefile('rwb', buffering=0)
n = int(sys.argv[2]); others = [dial() for _ in range(32)]; long = [dial() for _ in range(n)]
def ask(c): t = time.perf_counter(); c.write(b'sum\n'); assert c.readline() == b'ok\n'; return (time.perf_counter() - t) * 1000
[ask(c) for c in others + long]
for c in long: c.write(b'burn 250000\n')
time.sleep(.0005); t = time.perf_counter(); l = []
while time.perf_counter() - t < .6: l += [ask(c) for c in others]
[c.readline() for c in long]; took = time.perf_counter() - t; l.sort()
print(f'{n} calculate (all done after {took:.1f} s): {len(l)} others asked; median {l[len(l)//2]:.2f} ms, 99% {l[len(l)*99//100]:.2f}, longest {l[-1]:.1f}')

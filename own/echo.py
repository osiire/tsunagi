"""echo.py PROGRAM: what a client sees of the server that reads and answers"""
import socket, subprocess, sys, time, threading
A=b"HTTP/1.1 200 OK\r\nContent-Length: 13\r\n\r\nhello, world\n"
p=subprocess.Popen([sys.argv[1]]); ok=True
def check(what,x):
    global ok; ok&=bool(x); print("ok " if x else "BAD", what)
def conn():
    for _ in range(200):
        try: return socket.create_connection(("127.0.0.1",18391),5)
        except OSError: time.sleep(.02)
def read(s,n):
    b=b""
    while len(b)<n:
        d=s.recv(n-len(b))
        if not d: break
        b+=d
    return b
try:
    s=conn(); s.sendall(b"x"); check("one answer", read(s,len(A))==A)
    for _ in range(100): s.sendall(b"x"*300); r=read(s,len(A)); ok&=r==A
    check("100 more", ok)
    s.shutdown(socket.SHUT_WR); check("the end is seen", s.recv(10)==b"")
    l=[conn() for _ in range(300)]
    for c in l: c.sendall(b"y")
    check("300 at once", all(read(c,len(A))==A for c in l))
    for c in l[::2]: c.close()
    for c in l[1::2]: c.sendall(b"z")
    check("after half have gone", all(read(c,len(A))==A for c in l[1::2]))
    # data and the end at once
    for _ in range(50):
        c=conn(); c.sendall(b"q"); c.shutdown(socket.SHUT_WR); r=read(c,1000); ok&=r==A; c.close()
    check("data and the end together", ok)
    # broken off hard
    import struct
    for _ in range(50): c=conn(); c.sendall(b"q"); c.setsockopt(socket.SOL_SOCKET,socket.SO_LINGER,struct.pack("ii",1,0)); c.close()
    # who sends much and reads nothing: the server must stop, and the others go on
    c=socket.socket(); c.setsockopt(socket.SOL_SOCKET,socket.SO_RCVBUF,4096); c.connect(("127.0.0.1",18391)); c.settimeout(1); n=0
    try:
        while n<1_000_000_000: n+=c.send(b"w"*65536)
        check("stops reading", False)
    except TimeoutError: check("stops reading", True)
    d=conn(); d.sendall(b"x"); check("others go on meanwhile", read(d,len(A))==A)
    c.settimeout(5); got=0; whole=b""
    try:
        while got<len(A)*20: b=c.recv(65536); got+=len(b); whole+=b
    except TimeoutError: pass
    check("the rest of an answer comes, whole", got>=len(A)*20 and whole==(A*(len(whole)//len(A)+1))[:len(whole)])
    time.sleep(.3); import os
    left=len(os.listdir(f"/proc/{p.pid}/fd")); 
    for x in l+[c,d,s]: x.close()
    time.sleep(.5); check(f"all is closed ({left} -> {len(os.listdir(f'/proc/{p.pid}/fd'))})", len(os.listdir(f"/proc/{p.pid}/fd"))<12)
    check("still runs", p.poll() is None)
    if len(sys.argv)>2:  # a build with 1 second in place of 60
        a=conn(); a.sendall(b"x"); read(a,len(A)); t=time.time(); a.settimeout(5); check("who is silent is let go", a.recv(1)==b"" and .9<time.time()-t<1.5)
finally: p.terminate(); p.wait()
print("ALL GOOD" if ok else "NOT GOOD")

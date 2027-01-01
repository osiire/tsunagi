import socket,time,sys
def c(): s=socket.create_connection(("127.0.0.1",18391),5); s.settimeout(20); return s
R=b"GET /plain HTTP/1.1\r\nHost: a\r\n\r\n"
t=time.time(); a=c(); b=c(); b.sendall(R[:20]); d=c(); d.sendall(R); d.recv(999)
l=[c() for _ in range(1500)]; [x.sendall(R) for x in l]; print("crowd", sum(x.recv(999).startswith(b"HTTP/1.1 200") for x in l)); [x.close() for x in l]
print("half a head:", b.recv(999)[:30], round(time.time()-t,1)); print("nothing at all:", a.recv(999)[:30], round(time.time()-t,1))
d.sendall(R); print("who had an answer stays:", d.recv(99)[:15])

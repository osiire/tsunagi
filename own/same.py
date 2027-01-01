"""same.py PORT_A PORT_B CASES SEED: the same bytes to both servers, whole or in pieces, and the answers must be the same but for the date"""
import random, re, socket, sys, time
from concurrent.futures import ThreadPoolExecutor
A,B,cases,seed=map(int,sys.argv[1:5])
def req(r):
    m=r.choice(["GET"]*6+["HEAD","POST","PUT","get","G@T",""]); p=r.choice(["/plain"]*3+["/json","/long","/long","/huge","/json?x=1","/x","/%41%zz","/a/../b","*","","/"+"y"*r.choice([10,3000,9000]),"http://h/plain"])
    v=r.choice(["HTTP/1.1"]*8+["HTTP/1.0","HTTP/2.0","http/1.1","HTTP/1.1 x"])
    h=[] if r.random()<.06 else ["Host: a"]
    h+=r.sample(["Accept: */*","Connection: close","Connection: keep-alive","Connection: Keep-Alive, x","Accept-Encoding: gzip","Accept-Encoding: gzip","Accept-Encoding: deflate, gzip","Accept-Encoding: gzip;q=0","User-Agent: "+"u"*200,"Cookie: a=b; c=d","Host: b"," folded","No-Colon","X : y","X:\x01y","If-None-Match: \"x\"","Expect: 100-continue","Upgrade: h2c","Referer: /q"],r.choice([0,0,1,2,4]))
    body=""
    if m in("POST","PUT") or r.random()<.1:
        k=r.random(); n=r.choice([0,1,5,2000])
        if k<.5: body="b"*n; h.append(f"Content-Length: {n}")
        elif k<.7: body=f"{n:x}\r\n"+"c"*n+"\r\n"+("0\r\n\r\n" if n else "\r\n"); h.append("Transfer-Encoding: chunked")
        elif k<.8: h.append("Content-Length: "+r.choice(["x","-1","99999999999999","5, 5"]))
        elif k<.9: h+= ["Content-Length: 3","Transfer-Encoding: chunked"]; body="abc"
    nl=r.choice(["\r\n"]*12+["\n"])
    return (f"{m} {p} {v}{nl}"+"".join(x+nl for x in h)+nl+body).encode("latin1")
def case(i):
    r=random.Random(f"{seed}/{i}"); data=b"".join(req(r) for _ in range(r.choice([1,1,1,2,3,8])))
    if r.random()<.1: data=data[:r.randrange(len(data)+1)]
    if r.random()<.05: k=r.randrange(len(data)+1); data=data[:k]+bytes([r.randrange(256)])+data[k:]
    cuts=sorted(r.sample(range(len(data)),min(len(data),r.choice([0,0,0,1,3])))); return [data[a:b] for a,b in zip([0]+cuts,cuts+[len(data)])]
def talk(port,pieces):
    s=socket.create_connection(("127.0.0.1",port),10); s.settimeout(6); out=b""; end="end"
    try:
        for k,p in enumerate(pieces):
            if k: time.sleep(.004)
            s.sendall(p)
        s.shutdown(socket.SHUT_WR)
    except OSError: pass
    try:
        while d:=s.recv(65536): out+=d
    except TimeoutError: end="silent"
    except OSError: end="reset"
    s.close(); return re.sub(rb"Date: [^\r]*",b"Date:",out),end
def one(i):
    p=case(i)
    for k in range(4):
        x,y=talk(A,p),talk(B,p)
        if x==y: return None,x
    return (i,p,x,y),x
t=time.time()
with ThreadPoolExecutor(24) as e: l=list(e.map(one,range(cases)))
bad=[x for x,_ in l if x]; ans=[x for _,x in l]
import collections
print(f"{cases} cases, {sum(len(a[0]) for a in ans)} bytes, ends {dict(collections.Counter(a[1] for a in ans))}, statuses {dict(collections.Counter(s for a in ans for s in re.findall(rb'HTTP/1.. (...)',a[0])))}, {len(bad)} differ, {time.time()-t:.0f} s")
for i,p,x,y in bad[:4]: print("CASE",i,b"|".join(p)[:500],"\n  A",x[1],x[0][:400],"\n  B",y[1],y[0][:400])

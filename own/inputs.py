import random, struct, sys
random.seed(7); ok = [b"GET /plain HTTP/1.1\r\nHost: 127.0.0.1\r\nUser-Agent: load\r\nAccept: */*\r\n\r\n",
 b"GET /plain?a=b%20c HTTP/1.1\r\nHost: shop.example:8080\r\nConnection: keep-alive, Upgrade\r\nsec-ch-ua: \"Chromium\";v=\"140\"\r\nUser-Agent: Mozilla/5.0 (X11; Linux x86_64) AppleWebKit/537.36\r\nAccept: text/html,application/xhtml+xml;q=0.9,*/*;q=0.8\r\nAccept-Encoding: gzip, deflate, br\r\nAccept-Language: ja,en;q=0.8\r\nCookie: a=b; c=d\r\nIf-None-Match: \"x\"\r\n\r\n",
 b"POST /x HTTP/1.1\r\nHost: [::1]:80\r\nContent-Length: 5\r\nExpect: 100-continue\r\n\r\nhello", b"POST /y HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: gzip, chunked\r\n\r\n0\r\n\r\n",
 b"GET http://Host.example/p?q HTTP/1.0\r\nX:\t v \t\r\nX-A: caf\xe9\r\nX-B: \xe3\x81\x82\r\nConnection: Keep-Alive\r\n\r\nGET", b"OPTIONS * HTTP/1.1\r\nHost: q\r\n\r\n", b"HEAD /plain HTTP/1.1\r\nhOsT: A.B\r\nconnection:close\r\n\r\n"]
words = [b"\r\n", b"\n", b"\r", b" ", b":", b"\t", b"\x00", b"\x7f", b"\xff", b"\xc3\xa9", b"Host: b\r\n", b"Content-Length: 3\r\n", b"Transfer-Encoding: chunked\r\n", b"HTTP/2.0", b"#", b"Connection: close\r\n", b"Content-Length: 99999999999999999\r\n", b"[", b"]", b"CONNECT", b"*", b"X: y\r\n" * 101, b"/" + b"a" * 9000]
with open(sys.argv[1], "wb") as f:
    for i in range(int(sys.argv[2])):
        b = bytearray(random.choice(ok))
        for _ in range(random.choice([0, 0, 1, 1, 2, 4])):
            k = random.randrange(len(b) + 1); c = random.randrange(5)
            if c == 0 and b: del b[k:k + random.randrange(1, 8)]
            elif c == 1: b[k:k] = random.choice(words)
            elif c == 2 and k < len(b): b[k] = random.randrange(256)
            elif c == 3 and k < len(b): b[k] ^= 32
            else: l = random.randrange(len(b) + 1); b[k:k] = b[l:l + 20]
        f.write(struct.pack("<I", len(b)) + b)

"""numbroken.py SEEDS 0|1|2: one third of the mistakes in num.h on purpose. nums.sh must have been run before with KEEP=1, as its C and the answers of Lean are used again."""
import os, subprocess, sys
from concurrent.futures import ThreadPoolExecutor
S=sys.argv[1].split(','); H=open('num.h').read()
M=[('zeros at the end stay','while (n && !d[n - 1]) n--;',''),('-2^62 in two forms',' || (neg && d[0] == LIM)',''),('compared from the lowest','while (n--) if (a[n] != b[n]) return a[n] < b[n] ? -1 : 1;','for (long i = 0; i < n; i++) if (a[i] != b[i]) return a[i] < b[i] ? -1 : 1;'),
 ('carry lost','if (b->n) d[a->n] = __gmpn_add(d, a->d, a->n, b->d, b->n);','if (b->n) { __gmpn_add(d, a->d, a->n, b->d, b->n); d[a->n] = 0; }'),('sign of the larger lost','b = &p; neg = other; }','b = &p; }'),('sign of what is left','made(r, b.n, a.neg)','made(r, b.n, b.neg)'),
 ('sign of a quotient','a.n - b.n + 1, a.neg ^ b.neg)','a.n - b.n + 1, a.neg)'),('a word taken for the address','INL uint64_t LOW(V v) { return v & 1 ? U(v) : *(const uint64_t *)((Bytes *)v)->d; }','INL uint64_t LOW(V v) { return U(v); }'),('same without the sign','x->n == y->n && x->size','x->size'),
 ('only the same place is the same','if ((a | b) & 1) return 0;','return 0;'),('-2^62 made large','n >= -(int64_t)LIM, 1','n > -(int64_t)LIM, 1'),('small up to 2^63','return __builtin_expect(n < LIM, 1) ? N(n)','return __builtin_expect(n < 2 * LIM, 1) ? N(n)'),
 ('less than nothing','return cmpNum(a, b) <= 0 ? N(0) : sum(a, b, 1);','return sum(a, b, 1);'),('bits counted from the front','- 1 - __builtin_clzll','- __builtin_clzll'),('no zeros below','memset(d, 0, 8 * k);','memset(d, 1, 8 * k);'),('a shift by 64','(U(b) > 63 ? N(0) : N(U(a) >> U(b)))','N(U(a) >> (U(b) & 63))'),
 ('and, without the end','Limb x = a->d[i], y = i < b->n ? b->d[i] : 0;','Limb x = a->d[i], y = i < b->n ? b->d[i] : ~0ul;'),('what is left below 0','return p_Int_decNonneg(r) ? r : p_Int_add(r, p_Int_natAbs(b));','return r;'),('rounded the wrong way','p_Int_decNonneg(b) ? p_Int_sub(q, N(1)) : p_Int_add(q, N(1))','p_Int_decNonneg(b) ? p_Int_add(q, N(1)) : p_Int_sub(q, N(1))'),
 ('zeros in front of a text','while (z + 1 < n && !b->d[z]) z++;',''),('product overflows','!__builtin_mul_overflow(U(a), U(b), &r)','(r = U(a) * U(b), 1)')]
def one(k):
    name,a,b=M[k] if k>=0 else ('as it is','typedef','typedef'); d=f'rnd/nb{k}'; os.makedirs(d,exist_ok=True); assert H.count(a)==1 or k<0,(name,H.count(a)); open(f'{d}/num.h','w').write(H.replace(a,b,1)); o=open('own.h').read(); open(f'{d}/own.h','w').write(o); res=[]
    for s in S:
        if any(r!='same' for r in res): break
        c=f'rnd/n{s}'; open(f'{d}/r.c','w').write(open(f'{c}/r.c').read()); open(f'{d}/main.c','w').write(open(f'{c}/main.c').read())
        subprocess.run(['./cc','-O0','-fno-strict-aliasing','-w','-I',d,'-o',f'{d}/x',f'{d}/main.c'],check=True)
        try: p=subprocess.run([f'{d}/x'],capture_output=True,timeout=5); x=p.stdout; e=p.returncode
        except subprocess.TimeoutExpired: x=b''; e='time'
        w=open(f'{c}/a.txt','rb').read(); res.append('same' if x==w else f'{sum(p!=q for p,q in zip(x.split(b"\n"),w.split(b"\n")))} lines differ' + (f', ended {e}' if e else ''))
    return f'{"FOUND    " if any(r!="same" for r in res) else "not found"} {name}: {res}'
with ThreadPoolExecutor(3) as ex:
    for l in ex.map(one,([int(sys.argv[2][1:])] if sys.argv[2][0] == "=" else list(range(-1,len(M)))[int(sys.argv[2])::3])): print(l,flush=True)

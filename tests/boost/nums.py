"""nums.py SEED COUNT FILE: calculations with numbers of all sizes, at random. Lean and the generated C must say the same."""
import random, sys

r=random.Random(int(sys.argv[1])); N=int(sys.argv[2])
def nat():
    k=r.random()
    if k<.2: return r.randrange(0,12)
    if k<.55: return max(0,(1<<r.choice([31,32,61,62,63,64,65,126,127,128,129,192]))+r.randrange(-2,3))
    return r.getrandbits(r.choice([8,40,62,63,64,65,100,128,200,500,1500]))
def int_(): return nat()*r.choice([1,-1])
L=lambda n: f'({n} : Nat)' if n>=0 else f'({n} : Int)'
Z=lambda n: f'({n} : Int)'
out=[]
# The ends, each time.
P=2**62
for k,o,a,x,y in [('N','a >>> 64',77,0,0),('N','a >>> 63',P-1,0,0),('N','a >>> 64',P,0,0),('B','x - y == -4611686018427387904',0,-P-5,-5),('B','-x == y',0,P,-P),('B','x * y == -4611686018427387904',0,2**31,-2**31),('B','x + y == -4611686018427387904',0,-P-2**70,2**70),
    ('B','x == y',0,2**70,-2**70),('I','x / y',0,-P,-1),('I','Int.tdiv x y',0,-P,-1),('I','x % y',0,-P,-1),('I','x - y',0,-P,1),('I','-x',0,-P,0),('I','(x.natAbs : Int)',0,-P,0),('N','a + 1',P-1,0,0),('N','a - 1',P,0,0),('N','a * a',2**31,0,0),('N','a * a',2**32,0,0),('N','a % 1',P**3,0,0),('N','a / 0',P**3,0,0),('N','a % 0',P**3,0,0),
    ('I','x / y',0,P**2,0),('I','x % y',0,-P**2,0),('N','(List.range 600).foldl (fun n k => (n * 31 + (toString (2 ^ k + a)).length * 7 + ((toString (2 ^ k + a)).front.toNat)) % 1000003) 0',3,0,0),('N','(List.range 400).foldl (fun n k => (n * 31 + (toString (10 ^ k + a - 3)).hash.toNat) % 1000003) 0',3,0,0)]:
    out.append((k,o,a,1,1,x,y))
N+=len(out)
for i in range(N-len(out)):
    a,b,c=nat(),nat(),nat(); x,y=int_(),int_()
    if r.random()<.15: b=a
    if r.random()<.15: y=r.choice([x,-x])
    s=r.choice([0,1,5,61,62,63,64,65,127,128,200])
    e=r.randrange(0,7)
    o=r.choice([f'N a + b',f'N a - b',f'N b - a',f'N a * b',f'N a / b',f'N a % b',f'N (a * b + c) / b',f'N (a * b + c) % (b + 1)',f'N a ^ {e}',f'N Nat.gcd (a * c) (b * c)',f'N a &&& b',f'N a ||| b',f'N a ^^^ b',f'N a >>> {s}',f'N a <<< {s}',f'N Nat.log2 a',f'N a.toUInt64.toNat',f'N a.toUInt32.toNat',f'N a.toUInt8.toNat',f'N a.toUSize.toNat',
      f'N (a + b) - b',f'N (a.pred)',f'N (toString a).length',f'N ((toString a).toNat?).getD 1',
      f'B a < b',f'B a ≤ b',f'B a == b',f'B a + b - b == a',f'B (a * b) / (b + 1) < a',
      f'I x + y',f'I x - y',f'I x * y',f'I -x',f'I x / y',f'I x % y',f'I Int.tdiv x y',f'I Int.tmod x y',f'I Int.ediv (x * y) (y + 1)',f'I (x * y) % y',f'I (x + y) - y',f'I (x.natAbs : Int)',f'I (x.toNat : Int)',f'I x ^ {e}',
      f'B x < y',f'B x ≤ y',f'B x == y',f'B x + y - y == x',f'N (hash a).toNat',f'N (m.getD a 5)',f'N (((m.insert a b).insert b c).getD a 5)',f'N ((m.insert (a + 1) c).getD (a + 1) 5)'])
    k,o=o[0],o[2:]
    out.append((k,o,a,b,c,x,y))
h='module\npublic import Std.Data.HashMap\n@[expose] public section\nnamespace Rand\nopen Std\n'
for i,(k,o,*_) in enumerate(out):
    t={'N':'Nat','I':'Int','B':'Bool'}[k]
    h+=f'@[noinline] def g{i} (a b c : Nat) (x y : Int) (m : HashMap Nat Nat) : {t} := {o}\n'
h+='@[noinline] def nth (l : List Nat) (i : Nat) : Nat := l.getD i 0\n@[noinline] def nthI (l : List Int) (i : Nat) : Int := l.getD i 0\n'
# The numbers come once as they stand in the program, once read from a text.
for part in range(0,N,10):
    h+=f'def part{part//10} (i : Nat) (m : HashMap Nat Nat) : String := Id.run do\n  let mut s := ""\n'
    for j in range(part,min(N,part+10)):
        k,o,a,b,c,x,y=out[j]
        rd=lambda n: f'(("{n}".toNat?).getD 0 + i - i)' if j%2 else f'({n} + i - i)'
        h+=f'  s := s ++ "{j} " ++ toString (g{j} {rd(a)} {rd(b)} {rd(c)} ({x} + (i : Int) - (i : Int)) ({y}) m) ++ "\\n"\n'
    h+='  return s\n'
h+='def all (i : Nat) : String := Id.run do\n  let mut m : HashMap Nat Nat := {}\n  for k in [0:20] do m := m.insert (2 ^ (k * 13) + i) (3 ^ (k * 7))\n  let mut s := ""\n'+''.join(f'  s := s ++ part{p} i m\n' for p in range((N+9)//10))+'  return s\nend Rand\n'
open(sys.argv[3],'w').write(h)

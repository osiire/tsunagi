"""rand.py SEED FUNCTIONS FILE: writes functions of Lean at random, that change arrays in arrays, in objects, in lists and in tables, and look at old ones afterwards. Lean and the generated C must say the same."""
import random, sys
r=random.Random(int(sys.argv[1])); N=int(sys.argv[2]); out=[]
T=['A','AA','M','S','L','O','P']
head='''module
public import Std.Data.HashMap
@[expose] public section
namespace Rand
open Std
abbrev A := Array Nat
abbrev AA := Array (Array Nat)
abbrev M := HashMap Nat (Array Nat)
structure S where
  a : A := #[1]
  rows : AA := #[#[1], #[2, 3]]
  name : String := "x"
abbrev L := List (Array Nat)
abbrev O := Option (Array Nat)
abbrev P := Array S
def mix (n m : Nat) : Nat := (n * 31 + m) % 1000003
def dA (a : A) : Nat := a.foldl mix 7
def dAA (a : AA) : Nat := a.foldl (fun n x => mix n (dA x)) 8
def dM (m : M) : Nat := m.toList.foldl (fun n (k, x) => mix (mix n k) (dA x)) 9
def dS (s : S) : Nat := mix (mix (dA s.a) (dAA s.rows)) s.name.length
def dL (l : L) : Nat := l.foldl (fun n x => mix n (dA x)) 10
def dO : O → Nat | none => 3 | some a => dA a
def dP (p : P) : Nat := p.foldl (fun n x => mix n (dS x)) 11
def nA : A := #[4, 5, 6]
def nAA : AA := #[#[4], #[5, 6], #[]]
'''
looks=[]; fns=[]   # name, inputs, output
class F:
    def __init__(s,ins): s.v={t:[] for t in T+['N']}; s.k=0; s.lines=[]; s.fixed=False; [s.v[t].append(n) for n,t in ins]
    def new(s,t,e): s.k+=1; n=f'v{s.k}'; s.lines.append(f'let {n} : {"Nat" if t=="N" else t} := {e}'); s.v[t].append(n); return n
    def pick(s,t):
        l=s.v[t]
        if l and r.random()<.93: return l[-1] if r.random()<.55 else r.choice(l)
        return (lambda x: x if t=='N' else f'({x} : {t})')({'A':r.choice(['nA','#[7, 8]','(Array.replicate 3 2)']),'AA':r.choice(['nAA','#[nA, nA]','(Array.replicate 3 nA)','#[]']),'M':'{}','S':'{}','L':'[]','O':'none','P':r.choice(['#[{}]','(Array.replicate 2 {})']),'N':str(r.randrange(4))}[t])
def expr(f,t,d=0):
    p=f.pick; i=lambda: p('N') if r.random()<.4 else str(r.randrange(4))
    sub=lambda t: expr(f,t,d+1) if d<2 and r.random()<.35 else p(t)
    c=[]
    if t=='N': return r.choice([f'(dA {p("A")})',f'(dAA {p("AA")})',f'(dM {p("M")})',f'(dS {p("S")})',f'(dL {p("L")})',f'(dO {p("O")})',f'(dP {p("P")})',f'({p("A")}[{i()}]!)'])
    calls=[g for g in fns if g[2]==t]
    if calls and r.random()<.3: g=r.choice(calls); return '('+g[0]+''.join(' '+sub(x) for x in g[1])+')'
    if r.random()<.08 and d<2: return f'(if {p("N")} % 2 == 0 then {sub(t)} else {sub(t)})'
    fA=lambda: r.choice([f'(fun (x : A) => x.set! {i()} {i()})',f'(fun (x : A) => x.push {i()})',f'(fun (x : A) => x.set! 0 (x.size + {i()}))','(fun (x : A) => x.pop)',f'(fun (_ : A) => {p("A")})'])
    # The place is the same one, and the array as it was may be looked at later: as it is, or what was read there.
    def same():
        if f.fixed: return 'nAA'
        a=p('AA'); j=r.choice((i(),'0','1')); f.k+=1; x=f'w{f.k}'; f.lines.append(f'let {x} : A := {a}[{j}]!'); f.v['A'].append(x)
        return f'({a}.set! {j} ({x}.set! 0 {i()}))'
    if t=='A': c=[f'({sub("A")}.set! {i()} {i()})',f'({sub("A")}.set! {i()} {i()})',f'({sub("A")}.push {i()})',f'{p("A")}.pop',f'({sub("AA")}[{i()}]!)',f'({p("AA")}.getD {i()} {p("A")})',f'(({p("M")}).getD {i()} {p("A")})',f'({p("S")}).a',f'(({p("L")}).headD {p("A")})',f'(({p("O")}).getD {p("A")})',f'(({p("P")}.getD {i()} {{}}).a)',f'({p("A")}.map (· + 1))',f'(({sub("A")}.modify {i()} (· + 5)))',f'({p("AA")}.foldl (fun (a x : A) => a ++ x) #[])' if d==0 else f'{p("A")}']
    if t=='AA': c=[f'({sub("AA")}.modify {i()} {fA()})',f'({sub("AA")}.modify {i()} {fA()})',f'({p("AA")}.set! {i()} {sub("A")})',f'({p("AA")}.push {sub("A")})',f'({p("S")}).rows',f'#[{sub("A")}, {p("A")}]',f'(Array.replicate 3 {sub("A")})',f'({p("AA")}.map {fA()})',f'({p("L")}).toArray',f'(let a : AA := {p("AA")}; let x : A := a[{i()}]!; a.set! {i()} (x.set! 0 {i()}))',f'(let a : AA := {p("AA")}; let j := {i()}; let x : A := a[j]!; a.set! j (x.push {i()}))',same,same,same,f'(let a : AA := {p("AA")}; let j := {i()}; if h : j < a.size then (if h2 : 0 < a.size then a.swap 0 j h2 h else a) else a)',f'({p("AA")}.pop)',f'(({p("AA")}.zip {p("AA")}).map fun ((x, y) : A × A) => if x.size > 1 then x else y)']
    if t=='M': c=[f'({sub("M")}.insert {i()} {sub("A")})',f'({sub("M")}.insert {i()} {sub("A")})',f'({sub("M")}.modify {i()} {fA()})',f'({sub("M")}.modify {i()} {fA()})',f'({p("M")}.erase {i()})',f'({p("M")}.alter {i()} (fun o => o.map {fA()}))',f'(({p("AA")}.foldl (fun ((m, k) : M × Nat) (x : A) => (m.insert k x, k + 1)) ({p("M")}, {i()})).1)',f'((List.range 20).foldl (fun (m : M) k => m.insert (k % 11) ((m.getD (k % 11) #[]).push k)) {p("M")})']
    if t=='S': s=p('S'); c=[f'{{ {s} with a := {sub("A")} }}',f'{{ {s} with rows := {sub("AA")} }}',f'(let s : S := {s}; {{ s with a := s.a.set! {i()} {i()} }})',f'(let s : S := {s}; {{ s with rows := s.rows.modify {i()} {fA()}, name := s.name ++ "y" }})',f'(⟨{p("A")}, #[{p("A")}], "q"⟩ : S)',f'(let s : S := {s}; {{ s with a := s.rows[{i()}]! }})',f'({p("P")}.getD {i()} {s})',f'(match {s} with | ⟨a, b, c⟩ => if a.size > 2 then ⟨a.set! 1 9, b, c⟩ else ⟨a, b.push a, c⟩)']
    if t=='L': c=[f'({sub("A")} :: {p("L")})',f'(({p("L")}).map {fA()})',f'(({p("L")}).drop 1)',f'(({p("L")}).reverse)',f'({p("AA")}).toList',f'(match {p("L")} with | a :: l => a.set! 0 {i()} :: l | [] => [{p("A")}])',f'(({p("M")}).toList.map (·.2))']
    if t=='O': c=[f'(some {sub("A")})',f'(({p("O")}).map {fA()})',f'({p("M")})[{i()}]?',f'({p("AA")})[{i()}]?',f'({p("L")}).head?',f'(match {p("O")} with | some a => some (a.set! {i()} 2) | none => none)']
    if t=='P': s='(fun (s : S) => { s with a := s.a.set! '+i()+' 5 })'; u=f'(fun (s : S) => {{ s with rows := s.rows.modify {i()} {fA()} }})'; c=[f'({sub("P")}.modify {i()} {s})',f'({sub("P")}.modify {i()} {u})',f'({p("P")}.push {sub("S")})',f'({p("P")}.set! {i()} {p("S")})',f'({p("P")}.map {s})',f'(Array.replicate 2 {p("S")})']
    e=r.choice(c); e=e() if callable(e) else e; return f'({e} : {t})'
def loop(n):
    # A function that calls itself, with arrays that go round.
    t=r.choice(['AA','M','S','P','L','A']); f=F([('x',t),('y',t),('z','A'),('n','N')]); [f.new(u,expr(f,u)) for u in r.choices(T+[t],k=r.randrange(3))]
    a=expr(f,t); b=r.choice([f.pick(t),expr(f,t)]); z=expr(f,'A')
    if r.random()<.5: a,b=b,a
    body='\n'.join('    '+l for l in f.lines); q=F([('x',t),('y',t),('z','A')]); q.fixed=True; stop=expr(q,t)
    out.append(f'@[noinline] def f{n} (fuel : Nat) (x y : {t}) (z : A) : {t} := match fuel with\n  | 0 => {stop}\n  | n + 1 =>\n{body}\n    f{n} n {a} {b} {z}'.replace('\n\n','\n')); out.append(f'@[noinline] def g{n} (x y : {t}) : {t} := f{n} {r.randrange(1,6)} x y nA'); fns.append((f'g{n}',[t,t],t))
for n in range(N):
    if r.random()<.2: loop(n); continue
    ins=[(f'i{k}',r.choice(T)) for k in range(r.randrange(1,4))]; t=r.choice(T); f=F(ins)
    for u in r.choices(T+['N'],k=r.randrange(1,7)): f.new(u,expr(f,u))
    res=expr(f,t); args=''.join(f' ({a} : {u})' for a,u in ins)
    out.append(f'@[noinline] def f{n}{args} : {t} :=\n'+''.join('  '+l+'\n' for l in f.lines)+'  '+res); fns.append((f'f{n}',[u for _,u in ins],t))
    # The same, and then it looks at some that came before.
    for k in 'hk':
        have=[(u,x) for u in T for x in f.v[u]]; some=r.sample(have,min(len(have),r.choice((1,1,2,3))))
        out.append(f'@[noinline] def {k}{n}{args} : Nat :=\n'+''.join('  '+l+'\n' for l in f.lines)+f'  let res : {t} := {res}\n  let n := d{t} res\n  '+''.join('mix (' for _ in some)+'n'+''.join(f') (d{u} {x})' for u,x in some)); looks.append((f'{k}{n}',[u for _,u in ins]))
# All is called, one after the other, and what comes out goes into the next ones; at the end everything is looked at.
calls=[]; start='  let a0 : A := #[n, 2, 3, n]\n  let aa0 : AA := #[a0, #[n], #[1, n, 5]]\n  let m0 : M := (({} : M).insert 1 a0).insert 2 #[n, n]\n  let s0 : S := { a := a0, rows := aa0 }\n  let l0 : L := [a0, #[3, n]]\n  let o0 : O := some a0\n  let p0 : P := #[s0, {}]\n'
parts=[fns[i:i+8] for i in range(0,len(fns),8)]
for k,l in enumerate(parts):
    v={t:[t.lower()+'0'] for t in T}; b=start; d=[]
    for g,i,t in l: b+=f'  let r_{g} := {g}'+''.join(' '+r.choice(v[x]) for x in i)+'\n'; v[t].append(f'r_{g}')
    b+=''.join(f'  let q_{g} := {g}'+''.join(' '+r.choice(v[x]) for x in i)+'\n' for g,i in looks if g[1:] in [x[0][1:] for x in l]); q=[f'q_{g}' for g,i in looks if g[1:] in [x[0][1:] for x in l]]
    d=q+[f'd{t} {x}' for t in T for x in v[t]]
    calls.append(f'@[noinline] def part{k} (n : Nat) : String :=\n{b}  s!"{k}: {{[{", ".join(d)}]}}\\n"')
open(sys.argv[3],'w').write(head+'\n'.join(out)+'\n'+'\n'.join(calls)+'\ndef all (n : Nat) : String := '+' ++ '.join(f'part{k} n' for k in range(len(parts)))+'\nend Rand\n')

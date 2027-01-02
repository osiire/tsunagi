"""The decision for arrays in arrays made wrong on purpose, one place at a time. Do the random functions see it? Lean's answers are those of rand.sh."""
import os, re, subprocess, sys
from concurrent.futures import ThreadPoolExecutor
G=open('Give.lean').read(); O=open('own.h').read(); SEEDS=sys.argv[1].split(','); ONLY=sys.argv[2:]
os.environ['PATH']=os.path.expanduser('~/projs/tsunagi-ownership/.toolchain/lean-4.37.1-linux/bin:')+os.environ['PATH']; W=os.getcwd(); base=subprocess.run(['lake','env','printenv','LEAN_PATH'],capture_output=True,text=True).stdout.strip()
def one(s,a,b):
    assert s.count(a)>=1,a; return s.replace(a,b,1)
cases=[('as it is',G,O),
 ('what was read is as good as out, always',one(G,'| some i => !seen && onlySet e old i code jps k | none => false','| some _ => true | none => false'),O),
 ('nobody is ever needed later',one(G,'later.any (e.meets (e.pathOf x))','false'),O),
 ('a part that is looked at later does not count',one(G,'then s := s.put (l.drop p.length) else return .sh','then continue else return .sh'),O),
 ('the whole that is looked at later does not count',one(G,'then s := s.put (l.drop p.length) else return .sh','then s := s.put (l.drop p.length) else continue'),O),
 ('a part counts only in the outer object',one(G,'s := s.put (l.drop p.length) else return','s := (if l.length > p.length + 1 then s else s.put (l.drop p.length)) else return'),O),
 ('a result never has anything of the inputs',one(G,'if !plain then for (j, p) in i.keeps','if false then for (j, p) in i.keeps'),O),
 ('never copy before a call',one(G,'if s.follow p == .sh then copies','if false then copies'),O),
 ('never copy at the end of a way',one(G,'ending me copies\n    return ((.all, []), jumps.insert f j)','ending me []\n    return ((.all, []), jumps.insert f j)'),O),
 ('read twice, and the second as good as out',one(G,'some i => !seen && onlySet','some i => onlySet'),O),
 ('what is added to any array is new',one(G,'n == ``Array.push && e.empty.contains old.1','n == ``Array.push'),O),
 ('only the same place: any place will do',one(G,'j == i && none_ (rest','none_ (rest'),O),
 ('what comes after the change does not matter',one(G,'&& none_ (uses jps k)\n',' \n'),O),
 ('out of the array by a change at any place',one(G,'o == old && some i == l[2]?.join','o == old'),O),
 ('two that were read at one place are each alone',G.replace('here.length == 1','true'),O),
 ('one more name does not count',one(G,'if e.views.isEmpty then [] else match' if 'if e.views.isEmpty then [] else match' in G else '|| (e.places q).any fun (o, l) => o == r && l.isPrefixOf p',''),O),
 ('at a jump nothing is in two places',one(one(G,'if s == .sh && !e.isPlain x then names := [e.pathOf x] :: names else','if s == .sh && !e.isPlain x then names := [] :: names else'),'e := if mine.contains [deep] then e else e\'','e := e'),O),
 ('what was read and is looked at later does not count',one(G,'if e.views.isEmpty then [] else later','if true then [] else later'),O),
 ('what was read and put away does not count',one(G,'| some (l, _) => l.foldl (·.shareAt ·) e | none => e','| some _ => e | none => e'),O),
 ('all in a new array is its own',one(G,'return ← next (← add e x (.node []))','return ← next (← add e x .all)'),O),
 ('an object is as good as its best part',one(G,'if out.all (· == .all)','if out.any (· == .all)'),O),
 ('what comes back is no other name',one(G,'let name := i.out == .sh && !kept.isEmpty\n      unless name do for y in kept do e := e.shareAt y','let name := false'),O),
 ('a deep copy copies only the outer array',G,one(O,'if (!(d[i] & 1)) d[i] = newDeep(d[i]);','break;')),
 ('nothing is copied before it goes into an object',one(G,'if wanted && s != .all then copies := (j, [deep]) :: copies; out := .all :: out','if wanted && s != .all then out := .all :: out'),O),
 ('nothing is copied before it goes into an array',one(G,'if wanted && sv != .all then copies := (j, [deep]) :: copies; sv := .all','if wanted then sv := .all'),O),
 ('what get! gives for no place is its own',one(G,'copies := [(j, [deep])] else','copies := [] else'),O)]
def run(i):
    name,g,o=cases[i]; d=f'{W}/rg/{i}'; os.makedirs(d,exist_ok=True); env=dict(os.environ,LEAN_PATH=d+':'+base,ASAN_OPTIONS='detect_leaks=0')
    open(d+'/Give.lean','w').write(g); open(d+'/Emit.lean','w').write(open('Emit.lean').read()); open(d+'/own.h','w').write(o)
    for m in ('Give','Emit'):
        p=subprocess.run(['lean','-o',f'{d}/{m}.olean',f'{d}/{m}.lean'],env=env,capture_output=True,text=True)
        if p.returncode: return f'{name}: not valid: {p.stdout[:300]}'
    for s in SEEDS:
        r=f'{W}/rnd/{s}'; env['LEAN_PATH']=f'{d}:{r}:{base}'
        open(d+'/Go.lean','w').write(f'import Emit\nimport R{s}\nset_option maxHeartbeats 0\n#eval Own.Write.writeAll [``Rand.all] "{d}/r.c"\n')
        if os.path.exists(d+'/r.c'): os.remove(d+'/r.c')
        subprocess.run(['lean',d+'/Go.lean'],env=env,capture_output=True)
        if not os.path.exists(d+'/r.c'): return f'{name}: no C for seed {s}'
        open(d+'/main.c','w').write(open('main.rand.c').read()); subprocess.run(['./cc','-O1','-DCHECK','-fno-strict-aliasing','-w','-I'+d,'-o',d+'/own',d+'/main.c'],check=True)
        p=subprocess.run([d+'/own'],capture_output=True)
        if p.stdout!=open(r+'/a.txt','rb').read(): return f'{name}: FOUND with seed {s} ({"stopped" if p.returncode else "other answers"})'
    return f'{name}: not seen in {len(SEEDS)} seeds'
with ThreadPoolExecutor(3) as ex:
    for r in ex.map(run,[i for i in range(len(cases)) if not ONLY or i==0 or any(o in cases[i][0] for o in ONLY)]): print(r,flush=True)

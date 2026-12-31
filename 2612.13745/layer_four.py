"""Classification of which external triples can realize equality at 34.
Uses the exact four losses in the two normalized signed squares.
"""
from pathlib import Path
import hashlib,runpy,json,sys
from itertools import permutations,product,combinations
from collections import Counter
assert sys.flags.isolated and sys.flags.dont_write_bytecode and __debug__
p=Path(__file__).resolve().parent
def get(name,pin,code=False):
    f=p/name
    assert f.resolve()==f and f.is_file()
    b=f.read_bytes()
    assert hashlib.sha256(b).hexdigest()==pin
    return runpy.run_path(str(f))if code else json.loads(b)
f=get('cut_boards.py','8deb760a8546e6f0a2dcf3ce928f419e5659a8b8d256b5ff46052480b27ac57d',True)
a=get('five-01.json','cfdc39a17ac8aaf1e321fa92bd72264fb82e3436e812ed51073b3ca7364671ff')
k=get('cut-boards-01.json','c288b4ecbaf56ff22bb19b4c4707682db9670582d6e5c9ef60f093fae790c203')
assert [r['shape']for r in a if r['equality']]==['010234']
rep=a[-1]
P=list(combinations(range(5),2))
cuts=[(0,1),(0,2),(3,4)]
def edges(cut):
    return [[P.index(tuple(sorted((p[i],p[j]))))for i,j in P]
            for p in permutations(range(5))if {p[i]for i in cut}=={0,1}]
D=list(map(edges,cuts))
assert all(len(z)==12 for z in D)
def layer(rows,i):
    T=[(r,c,int(rows[r][c]))for r,c in product(range(5),repeat=2)if r!=c]
    G=[tuple(tuple(sorted(x))for x in zip(u,v))
       for u,v in combinations(T,2)if all(m!=n for m,n in zip(u,v))]
    eq=[g for g in G if not sum(z in c for t,c in zip(g,cuts)for z in t)%2]
    assert len(eq)==38
    S=[tuple(P.index(x)for x in g)for g in eq if g[i]==cuts[i]]
    assert len(S)==(4 if i!=2 else 0)
    return S
choices=set();pre=[]
for Q,stat in rep['equality']:
    for i in range(3):
        L=layer(Q,i)
        if L:
            pre.append(L)
            for j,k0 in permutations([h for h in range(3)if h!=i]):
                for x,y in product(D[j],D[k0]):
                    d=frozenset((x[t[j]],y[t[k0]])for t in L)
                    assert len(d)==4
                    choices.add(d)
assert len(pre)==4
def evaluate(S,i):
    j,t=[z for z in range(3)if z!=i]
    E={(x[j],x[t])for x in S if x[i]==0}
    return sum(T<=E for T in choices)
target=f['classify']()[0]
assert hashlib.sha256(json.dumps(target,separators=(',',':')).encode()).hexdigest()==k['digest']
good=[]
for t,n,b,axes,S in target:
    if b!='layer':continue
    score=sum(evaluate(S,i)for i in axes)
    if score:good.append([t,n,len(S),axes,score])
print(json.dumps(dict(size=len(choices),preimages=pre,admit=len(good),
        boards=sum(x[1]for x in good),bySize=sorted(Counter((x[2],x[4])for x in good).items()),
        representatives=good),indent=1))

"""Equality at 34 for common-cut noncyclic external triples.
Normalize the old square first. No enumeration of unrestricted eleven by eleven arrays.
"""
from pathlib import Path
from itertools import permutations,combinations,product
from collections import Counter
import json,sys,hashlib,runpy
assert sys.flags.isolated and sys.flags.dont_write_bytecode and __debug__
p=Path(__file__).resolve().parent
def verified(name,pin):
    f=p/name
    assert f.resolve()==f and f.is_file()
    b=f.read_bytes()
    assert hashlib.sha256(b).hexdigest()==pin
    return b
verified('cut_boards.py','8deb760a8546e6f0a2dcf3ce928f419e5659a8b8d256b5ff46052480b27ac57d')
d=runpy.run_path(str(p/'cut_boards.py'))
S=json.loads(verified('layer-four-01.json','458da910e6d29ccd49e925bf51efc7bf3c33c93d2519ffa5fbe7906f028e295e'))['representatives']
A=json.loads(verified('five-01.json','cfdc39a17ac8aaf1e321fa92bd72264fb82e3436e812ed51073b3ca7364671ff'))[-1]['equality']
R=range(5)
I=range(3)
G=range(6)
P=list(combinations(R,2))
Q=A[0][0]
cut=((0,1),(0,2),(3,4))
def cells(Q):
    return {(i,j,int(Q[i][j]))for i,j in product(R,repeat=2)}
points=cells(Q)
def rename(X,axes,g):
    return {(g[v[axes[0]]],g[v[axes[1]]],g[v[axes[2]]])for v in X}
def orbit():
    base=[]
    images=set()
    for axes,g in product(permutations(I),permutations(R)):
        C=tuple(tuple(sorted(g[i]for i in cut[j]))for j in axes)
        X=rename(points,axes,g)
        images.add((C,tuple(sorted(X))))
        if C==cut:
            assert X in [cells(r[0])for r in A]
            if X==points:base.append((axes,g))
    assert len(images)==360 and len(base)==2
    assert sorted(x[0]for x in base)==[(0,1,2),(1,0,2)]
    return base
def losses(diag):
    W=[a for a in points if diag[a[0]]!=a[1]]
    L=[tuple(tuple(sorted(w))for w in zip(x,y))
          for x,y in combinations(W,2)if all(u!=v for u,v in zip(x,y))]
    assert len(set(L))==len(L)==100
    mono=[w for w in L if not sum(u in t for c,t in zip(w,cut)for u in c)%2]
    return len(mono),[[w for w in mono if w[i]==cut[i]]for i in I]
old=[(''.join(map(str,t)),losses(t)[0])for t in permutations(R)
    if len({Q[i][j]for i,j in enumerate(t)})==5]
assert old==[('01234',38),('03412',44),('04321',44)]
loss=losses(tuple(R))[1]
assert list(map(len,loss))==[4,4,0]
M=[[g for g in permutations(R)if {g[i]for i in c}=={0,1}]for c in cut]
assert all(len(m)==12 for m in M)
def transforms(i):
    j,k=[h for h in I if h!=i]
    result=Counter()
    for a,b in product(M[j],M[k]):
        def index(g,c):return P.index(tuple(sorted(g[x]for x in c)))
        pattern=tuple(sorted((index(a,w[j]),index(b,w[k]))for w in loss[i]))
        assert len(set(pattern))==4
        result[pattern]+=1
    assert sum(result.values())==144
    return result
tr=[transforms(i)for i in (0,1)]
def central(t):
    return [g for g in d['Group']if all(g[f[i]]==f[g[i]]
        for k in t for f in d['B'][k] for i in G)]
def audit():
    trace=[]
    total=0
    stabilizers=Counter()
    seen=set()
    hcounts=Counter()
    byCase=Counter()
    per=[]
    for seed,count,special,axis,words in S:
        O=d['orbit'](tuple(seed))
        assert len(O)==count and seen.isdisjoint(O)
        seen.update(O)
        Z=central(seed)
        assert 72%len(Z)==0
        subtotal=0
        for t in sorted(O):
            F=set(d['failures'](*t))-d['odd']
            assert len(F)==special
            axes=[i for i in I if all(w[i]==0 for w in F)]
            assert len(axes)==1
            i=axes[0]
            if i==2:continue
            j,k=[h for h in I if h!=i]
            E={(w[j],w[k])for w in F}
            n=12*sum(v for pts,v in tr[i].items()if set(pts)<=E)
            hcounts[i]+=n
            byCase[n]+=1
            trace.append([t,i,n])
            subtotal+=n
        assert subtotal==4*count*words
        total+=subtotal
        stabilizers[len(Z)]+=subtotal
        per.append([seed,len(Z),subtotal])
    assert len(seen)==360 and hcounts[0]==hcounts[1]
    w=sum(k*v for k,v in stabilizers.items())
    assert w%144==0
    return dict(orderedExternal=len(seen),normalized=total,stabilizers=sorted(stabilizers.items()),
       axis=sorted(hcounts.items()),counts=sorted(byCase.items()),per=per,
       markedIsotopy=3*w//72,markedMain=w//144,
       trace=hashlib.sha256(json.dumps(trace,separators=(',',':')).encode()).hexdigest())
if __name__=='__main__':
    print(json.dumps(dict(old=old,symmetries=orbit(),lossPatterns=[len(v)for v in tr],result=audit()),indent=1))

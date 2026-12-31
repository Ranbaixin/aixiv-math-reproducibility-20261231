"""Three external boards preserving a common bipartition into triples.
No other input. The ordering around the triangle is column -> symbol -> row -> column.
"""
from itertools import combinations,permutations,product
from functools import lru_cache
from collections import Counter
import sys,json,hashlib
assert sys.flags.isolated and sys.flags.dont_write_bytecode and __debug__
I=range(3)
J=range(6)
trips=list(combinations(J,3))
pairs=list(combinations(range(5),2))
index={frozenset(t):i for i,t in enumerate(trips)}
comp=[index[frozenset(J)-set(t)]for t in trips]
def inverse(g):return tuple(g.index(x)for x in J)
def board(a,b,c,d,e):
    inner=[tuple(x//3*3+(x+(a if x>=3 else 1)*t)%3 for x in J)for t in (1,2)]
    outer=[tuple(3+(b*x+t)%3 if x<3 else (c*x+d*t+e)%3 for x in J)for t in I]
    z=tuple(sorted(inner)+sorted(outer))
    assert all(sorted(g)==list(J)for g in z)
    assert all({g[i] for g in z}==set(J)-{i} for i in J)
    return z
B=[board(*s,e)for s in product((-1,1),repeat=4)for e in I]
idB={f:i for i,f in enumerate(B)}
assert len(idB)==48
def conjugate(f,g):
    m=inverse(g)
    return tuple(sorted(tuple(g[h[m[x]]]for x in J)for h in f))
Group=[g for g in permutations(J)if len(set(x//3 for x in g[:3]))==1]
assert len(Group)==72
action=[[idB[conjugate(f,g)]for f in B]for g in Group]
rev=[idB[tuple(sorted(map(inverse,f)))]for f in B]
def orbit(t):
    return {u[i:]+u[:i] for A in action for w in (t,tuple(rev[j]for j in reversed(t)))
            for u in [tuple(A[j]for j in w)]for i in I}
def transitions(f):
    R=[]
    for u in pairs:
        a,b,c=[f[i]for i in range(5)if i not in u]
        rows=[]
        for t in trips:
            choices=set()
            for i,j,k in permutations(t):
                S=frozenset((a[i],b[j],c[k]))
                if len(S)==3:choices.add(comp[index[S]])
            rows.append(tuple(sorted(choices)))
        R.append(tuple(rows))
    return R
T=[transitions(f)for f in B]
# Matrix entry i,j has bit 20*i+j. Composition of relations is Boolean.
Flat=[[sum(1<<(20*i+j)for i,row in enumerate(R)for j in row)for R in Rt]for Rt in T]
@lru_cache(None)
def need(x,y):
    def D(P,Q):
        return sum(1<<(20*k+i)for i,S in enumerate(P)for k in {k for j in S for k in Q[j]})
    return [D(P,Q)for P in T[x]for Q in T[y]]
def failures(x,y,z):
    return [(p//10,p%10,k)for p,w in enumerate(need(x,y))
            for k,h in enumerate(Flat[z])if not w&h]
mixed=set(range(1,7))
odd={w for w in product(range(10),repeat=3)if sum(t in mixed for t in w)%2}
assert len(odd)==504
def cyclic_board(f):
    for g in f:
        x=tuple(J)
        powers=set()
        for i in range(5):
            x=tuple(g[j]for j in x)
            powers.add(x)
        if powers==set(f):return True
    return False
def classify():
    remain=set(product(range(48),repeat=3))
    results=[]
    seen=Counter()
    for triple in product(range(48),repeat=3):
        if triple not in remain:continue
        orb=orbit(triple)
        assert triple==min(orb) and orb<=remain
        remain.difference_update(orb)
        failed=set(failures(*triple))
        assert odd<=failed
        S=sorted(failed-odd)
        layers=[j for j in I if all(w[j]==0 for w in S)]
        cyclic=len(set(triple))==1 and cyclic_board(B[triple[0]])
        assert cyclic==(len(S)==18 and not layers)
        mode='translations' if cyclic else 'empty' if not S else 'layer' if layers else 'small'
        assert mode!='small' or len(S)<=3
        results.append([triple,len(orb),mode,layers,S])
        seen[mode]+=len(orb)
    assert not remain and sum(seen.values())==48**3
    return results,seen
if __name__=='__main__':
    data,stats=classify()
    print(json.dumps(dict(orbitCount=len(data),sizes=sorted(Counter(v[1]for v in data).items()),
      representatives=sorted(Counter(v[2]for v in data).items()),labelled=stats,
      exceptional=sorted(Counter(len(v[-1])for v in data).items()),
      translations=[v for v in data if v[2]=='translations'],
      digest=hashlib.sha256(json.dumps(data,separators=(',',':')).encode()).hexdigest()),indent=1))

"""An eleven by eleven example. Count actual transversals after excluding the full diagonal."""
from itertools import combinations
from collections import Counter
from functools import lru_cache
import sys,json
assert __debug__ and sys.flags.isolated and sys.flags.dont_write_bytecode
rows=["021438A9576","31420675A89","432017569A8","1403298A765","20314A98657","78A69504123","5A978460312","6985A047231","956A7132840","A7586213094","8679532140A"]
M=[[int(ch,11)for ch in r]for r in rows]
J=range(11);I=range(5);G=range(6)
assert all(sorted(r)==list(J)for r in M+list(zip(*M)))
assert all(M[i][i]==i for i in J)
assert all(M[i][j]<5 for i in I for j in I)
B=[tuple(M[i][j+5]-5 for j in G)for i in I]
C=[tuple(next(j for j in G if M[j+5][i]==x+5)for x in G)for i in I]
R=[tuple(next(j for j in G if M[x+5][j+5]==i)for x in G)for i in I]
assert all(sorted(f)==list(G)and len({(i//3)^(f[i]//3)for i in G})==1 for f in B+C+R)
assert set(B)==set(C) and set(B)!=set(R)
def blocks(g):return all(g[x]//3==x//3 for x in G)
parts=[tuple(i for i,t in enumerate(q)if blocks(t))for q in (B,C,R)]
assert parts==[(1,2),(0,3),(0,4)]
cells=[(i,j,M[i][j])for i in I for j in I if i!=j]
pairs=[(p,q)for p,q in combinations(cells,2)if all(a!=b for a,b in zip(p,q))]
assert len(pairs)==100
def mono(pair):
    return not(sum(x in t for u in pair for x,t in zip(u,parts))%2)
# Count completions of each prescribed pair, using original row labels only.
@lru_cache(None)
def suffix(i,c,s):
    if i==11:
        assert c==s==2047
        return 1
    return sum(suffix(i+1,c|1<<j,s|1<<v) for j,v in enumerate(M[i])
               if j!=i and c>>j&1==0 and s>>v&1==0)
def start(i,c,s,old):
    if i==5:
        assert len(old)==2
        yield tuple(old),suffix(i,c,s)
        return
    for j,v in enumerate(M[i]):
        if j==i or c>>j&1 or s>>v&1:continue
        t=old+[(i,j,v)]if j<5 else old
        if len(t)<=2<=len(t)+4-i:
            yield from start(i+1,c|1<<j,s|1<<v,t)
totals=Counter()
for t,d in start(0,0,0,[]):
    assert t in pairs
    totals[t]+=d
grand=suffix(0,0,0)
assert sum(totals.values())==grand>0
assert all(mono(t)for t in pairs if totals[t])
valid=[t for t in pairs if mono(t)]
loss=[t for t in valid if not totals[t]]
assert len(valid)==38 and len(loss)==4 and all({p[2]for p in t}=={0,4}for t in loss)
print(json.dumps(dict(rows=rows,threeFamilies=[B,C,R],cuts=parts,legal=len(pairs),mono=len(valid),
    extends=len(valid)-len(loss),exceptions=loss,disjoint=grand,
    counts=sorted(Counter(totals[t]for t in pairs).items())),indent=1))

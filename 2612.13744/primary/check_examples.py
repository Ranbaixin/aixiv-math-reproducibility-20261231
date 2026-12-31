"""Reconstruct squares directly from the equations, enumerate rows, verify disjoint counts."""
from itertools import product
from pathlib import Path
import sys,json,hashlib
sys.path.insert(0,str(Path(__file__).parent.resolve()))
from classes import eps,F,S,linear
assert sys.flags.isolated and __debug__
def square(h,l,c):
    cells=set()
    for x in product(range(2),repeat=3):
        if sum(x)%2:cells.add(x)
    for x in range(2,11):cells.add((x,)*3)
    e=eps(h)
    for i,j,t,u,v in product(F,F,(0,1),F,F):
        if (v-u-e[i][j]*(1-2*t))%3:continue
        x=(t,u+3*j+2,v+3*j+2)
        cells.add(x[-i:]+x[:-i])
    for s,a,d in zip(S,l,c):
        for tags in product(F,repeat=3):
            if (sum(x*y for x,y in zip(tags,linear[a]))-d)%3==0:
                cells.add(tuple(2+3*j+tags[j]for j in s))
    assert len(cells)==121 and all(len({(t[i],t[i-1])for t in cells})==121 for i in F)
    return cells
def crosscheck(L,full=False):
    g={(r,c):s for r,c,s in L}
    # Traverse all rows in descending order and use Python integer bit masks.
    both=[[(c,1<<c,1<<g[r,c])for c in range(11)]for r in range(11)]
    def gen(seq,a,b,w):
        if not seq:
            assert not a and not b
            yield tuple(i*11+((w>>(4*i))&15)for i in range(11)),w
            return
        r=seq[0]
        for c,h,k in both[r]:
            if h&a and k&b:
                yield from gen(seq[1:],a^h,b^k,w|(c<<(4*r)))
    seq=tuple(range(10,-1,-1))
    T=dict(gen(seq,2047,2047,0))
    n=len(T)
    assert len(set(T.values()))==n
    masks=[0]*121
    for i,u in enumerate(T):
        for cell in u:masks[cell]|=1<<i
    total=0;degrees={};score=[]
    for u,w in T.items():
        mask=0
        for cell in u:mask|=masks[cell]
        degree=n-mask.bit_count()
        degrees[w]=degree
        total+=degree
    low=min(degrees.values());high=max(degrees.values())
    for x in F:
        D=set(range(2+3*x,5+3*x))|{0,1}
        sats={11*r+c for r,c,s in L if r in D and c in D and s in D}
        assert len(sats)==25
        inside=[(set(u),set(u)&sats)for u in T]
        hits=[]
        for t,d in inside:
            if len(d)!=5:continue
            ok={tuple(sorted(b))for u,b in inside if u.isdisjoint(t)}
            assert all(len(v)==2 for v in ok)
            hits.append(len(ok))
        assert len(hits)==3
        score.extend(sorted(hits))
    return [n,low,sum(d==low for d in degrees.values()),high,sum(d==high for d in degrees.values()),total],score,degrees
def test(row,t):
    i,h,*u=row
    assert len(u)==15 and i==t[0]
    graph=square(h,u[:6],u[6:12])
    result,s,d=crosscheck(graph)
    assert t[1:7]==result and t[9:]==s
    assert d[t[7]]==t[2] and d[t[8]]==t[4]
    return dict(id=i,stats=result,marked=s,canonical=hashlib.sha256(json.dumps(sorted(graph)).encode()).hexdigest())
if __name__=="__main__":
    rows=[list(map(int,q.split())) for q in Path("class-01.txt").read_text().splitlines()]
    ts={t[0]:t for q in Path(sys.argv[1]).read_text().splitlines()if (t:=list(map(int,q.split())))}
    print(json.dumps([test(rows[k],ts[k])for k in map(int,sys.argv[2:])],sort_keys=True))

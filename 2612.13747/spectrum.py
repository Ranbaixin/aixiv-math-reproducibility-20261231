"""Lift every local obstruction to all marked labelings. No sampling or symmetry quotient."""
from pathlib import Path
from collections import defaultdict,Counter
from itertools import product,combinations
from math import factorial
import json,hashlib,sys
assert __debug__ and sys.flags.isolated
SIGNS=(1,-1)
CORE={3:1,4:-1}
TRI=range(3)
def rot(t,i):return t[i:]+t[:i]

def list_pairs():
    sq={}
    for x in product(CORE,repeat=3):
        if CORE[x[0]]*CORE[x[1]]*CORE[x[2]]==-1:sq[x]='Q'
    t={(4,4,4),(0,0,0)}
    for i in TRI:
        sq[i,i,i]='S'
        for a,b in CORE.items():
            for z in TRI:
                sq[rot((a,z,(z+b)%3),-i)]="XYZ"[i]
        t.add(rot((3,1,2),-i))
    assert len(sq)==25 and t<=sq.keys() and len(t)==5
    assert all(len({rot(x,i)[:2]for x in sq})==25 and len({x[i] for x in t})==5 for i in TRI)
    pairs=defaultdict(list)
    for x,y in combinations(sorted(sq.keys()-t),2):
        axes=tuple(tuple(sorted(z))for z in zip(x,y))
        if any(a==b for a,b in axes):continue
        pair="".join(sorted([sq[x],sq[y]]))
        if "S" in pair and pair!="SS":pair="one"
        pairs[pair].append(axes)
    assert {k:len(v)for k,v in pairs.items()}==dict(QX=8,QY=8,QZ=8,XX=2,YY=2,ZZ=2,XY=17,XZ=17,YZ=17,SS=1,one=18)
    assert len(set(p for v in pairs.values() for p in v))==100
    return pairs

# Each ordered pair of slopes has 144 possible remaining parameters.
P=list(product(SIGNS,SIGNS,SIGNS,TRI,SIGNS,TRI))
def encode(chosen,state,signs):
    a,rho,l,b,e,k=state
    s,r=signs
    core=[CORE[z] for z in chosen if z in CORE]
    other=[z for z in chosen if z in TRI]
    if len(core)==2:return 0,0,s,r,0,k,e
    if len(core)==1:
        u=-a*core[0]
        c=(l*other[0]+b)%3
        return u,u*rho,s,r,c,(e*c+k)%3,e
    c=(l*(-sum(other))+b)%3
    return 1,rho,s,r,c,(e*c+k)%3,1

def compressed():
    rev=defaultdict(list)
    for chosen in combinations(range(5),2):
        for signs in product(SIGNS,repeat=2):
            for i,v in enumerate(P):rev[chosen,encode(chosen,v,signs)].append(i)
    assert set(map(len,rev.values()))=={2,8,24}
    return rev

def extract(s,i):
    return [(s[t],P[j]) for t,j in enumerate((i//20736,(i//144)%144,i%144))]

def solve(data):
    groups=list_pairs()
    assert data["SS"]["exceptions"]==[] and data["SS"]["bad"]==0
    index=compressed()
    counts={}
    totals=Counter()
    entries=Counter()
    num=144**3
    for name in ("QY","YY","XZ"):
        section=data[name]
        E=[tuple(tuple(x) for x in p)for p in section["exceptions"]]
        assert len(set(E))==len(E)==section["bad"]
        for i in TRI:
            for chosen in groups[name]:
                fields=rot(chosen,i)
                for ex in E:
                    z=rot(ex,i)
                    sig=tuple(m[2:4]for m in z)
                    if sig not in counts:counts[sig]=bytearray(num)
                    block=counts[sig]
                    a,b,c=[index[k,p]for k,p in zip(fields,z)]
                    assert a and b and c
                    entries[name]+=len(a)*len(b)*len(c)
                    for u in a:
                        for v in b:
                            start=(144*u+v)*144
                            for w in c:block[start+w]+=1
    hist={}
    examples={}
    for sig in product(tuple(product(SIGNS,repeat=2)),repeat=3):
        if sig not in counts:
            totals[82]+=num
            continue
        block=counts[sig]
        h=Counter(block)
        assert sum(h.values())==num
        key="".join("+" if a==1 else "-" for pair in sig for a in pair)
        hist[key]={82-j:n for j,n in h.items()}
        for j,n in h.items():
            totals[82-j]+=n
            if 82-j not in examples:examples[82-j]=extract(sig,block.index(j))
    assert len(groups["one"])==18
    assert sum(totals.values())==576**3 and sum((82-i)*v for i,v in totals.items())==sum(entries.values())
    m=factorial(11)**3//72
    return dict(checks=sum(totals.values()),obstructions=dict(entries),
                always=64-len(hist),slopes=hist,multiplicity=m,counts=dict(totals),
                labeled_marked={s:m*v for s,v in totals.items()},examples=examples)

if __name__=="__main__":
    raw=(Path(__file__).parent/"relations-01.json").read_bytes()
    assert hashlib.sha256(raw).hexdigest()=="f36bc0d42d8ad50a056e29a2e53e0909e3846bcd45e62bb809600a34ad190eb5"
    ans=solve(json.loads(raw))
    print(ans["counts"],ans["obstructions"],ans["always"],file=sys.stderr)
    print(json.dumps(ans,sort_keys=True))

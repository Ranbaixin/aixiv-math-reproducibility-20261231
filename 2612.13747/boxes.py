"""Independent exhaustion via inverse permutations and 20^3 Cartesian boxes.
Reads the obstruction report, not the implementation that produced it.
"""
from itertools import product,combinations,permutations
from pathlib import Path
from collections import Counter
from hashlib import sha256
import json,sys
assert __debug__ and sys.flags.isolated
F=(0,1,2)
S=(-1,1)
M=tuple(frozenset(a) for a in combinations(range(6),3))
C=tuple(frozenset(range(6))-a for a in M)
def params(q):
    # All surviving matchings on three labels. Count by the number of cores left.
    for s,r in product(S,S):
        if q==3:
            for h,e in product(F,S):yield 0,0,s,r,0,h,e
        elif q==2:
            for u,v,h,e,c in product(S,S,F,S,F):yield u,v,s,r,c,h,e
        else:
            for v,c,h in product(S,F,F):yield 1,v,s,r,c,h,1

def inverse(q,key):
    u,v,s,r,c,h,e=key
    rows=[]
    if q!=3:
        for a in ((1,-1) if q==1 else (1,)):
            rows.append([3*j+(y-a*(u,v)[j])%3 for j in (0,1) for y in F])
    for t in ((0,),(-1,1),F)[q-1]:
        rows.append([3+(r*(y-h-e*t))%3 for y in F]+[(s*(y-t-c))%3 for y in F])
    assert len(rows)==3 and all(sorted(z)==list(range(6)) for z in rows)
    return rows

def make(q):
    names=tuple(params(q))
    lookup={a:i for i,a in enumerate(M)}
    box=[[0]*20 for i in M]
    for pos,x in enumerate(names):
        r0,r1,r2=inverse(q,x)
        for j,R in enumerate(C):
            for a,b,c in permutations(R):
                U=frozenset((r0[a],r1[b],r2[c]))
                if len(U)==3:box[lookup[U]][j]|=1<<pos
    return names,box

def bits(n):
    while n:
        b=n&-n
        yield b.bit_length()-1
        n-=b

def exhaust(q,r,published,lib):
    outer,A=lib[q]
    mid,B=lib[r]
    w=len(outer)
    # A term for each X, Y, Z occupancy. Positions in row Y are all
    # parameters with domain Y and range the complement of Z.
    strip=[[sum(1<<(w*t) for t in bits(a))for a in row] for row in A]
    reach=[0]*len(mid)
    for x,y,z in product(range(20),repeat=3):
        b=A[y][z]*strip[x][y]
        if b:
            for i in bits(B[z][x]):reach[i]|=b
    zero=[]
    allpairs=(1<<(w*w))-1
    for i,b in enumerate(reach):
        for j in bits(b^allpairs):
            assert j<w*w
            zero.append((outer[j%w],mid[i],outer[j//w]))
    got={tuple(map(tuple,v))for v in published["exceptions"]}
    assert len(got)==len(zero)==published["bad"] and got==set(zero)
    assert published["checks"]==w*w*len(mid)
    d=Counter("".join("-" if a<0 else "+" for v in z for a in v[2:4])for z in zero)
    assert d==published["slopes"]
    return dict(cases=w*w*len(mid),failure=len(zero),
                slopes=dict(d),boxes=8000,success=sum(z.bit_count()for z in reach))

if __name__=="__main__":
    p=Path(__file__).parent
    raw=(p/"relations-01.json").read_bytes()
    doc=json.loads(raw)
    lib={q:make(q)for q in (1,2,3)}
    out={k:exhaust(q,r,doc[k],lib) for k,q,r in (
        ("YY",1,3),("QY",2,3),("XZ",2,1),("SS",1,1))}
    print(json.dumps(dict(source=sha256(raw).hexdigest(),cases=out),sort_keys=True))

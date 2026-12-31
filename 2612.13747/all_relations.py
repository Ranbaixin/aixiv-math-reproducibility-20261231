"""Order 11 with three subsquares. Exhaust all local matching relations.
Axes in cyclic order. An edge from U to V may start in either external layer.
Each word encodes one row of a 20 x 20 relation. No assumed symmetry of L.
"""
from itertools import product
from collections import Counter
import hashlib,json,sys
assert __debug__ and sys.flags.isolated
N=range(3)
MASKS=tuple(i for i in range(64) if i.bit_count()==3)
INDEX={v:i for i,v in enumerate(MASKS)}
assert len(MASKS)==20
BOTH=(-1,1)
def bits(x):
    while x:
        b=x&-x
        yield b.bit_length()-1
        x^=b

def parameters(q):
    # q = the number of surviving noncore labels.
    # A core label pairs layers to themselves by shifts u,v. Two come in pairs.
    # For a crossing label t, layer 0 uses slope s and intercept c+t.
    # Layer 1 uses slope r and intercept h+e*t.
    if q==1:
        core=((1,-1),(1,1))
        extras=product(N,N,[1])
    if q==2:
        core=tuple(product(BOTH,repeat=2))
        extras=product(N,N,BOTH)
    if q==3:
        core=((0,0),)
        extras=product([0],N,BOTH)
    for (u,v),(s,r),(c,h,e) in product(core,product(BOTH,repeat=2),extras):
        yield (u,v,s,r,c,h,e)

def relation(q,pars):
    u,v,s,r,c,h,e=pars
    def edges(offsets,signs,cross):
        return tuple((1<<(3*j+i),1<<(3*(j^cross)+(signs[j]*i+offsets[j])%3))
                     for j in (0,1) for i in N)
    labels=[edges((u*f,v*f),(1,1),0) for f in ((),(1,-1),(1,),())[q]]
    labels.extend(edges((c+t,h+e*t),(s,r),1) for t in ((),(0,),BOTH,N)[q])
    assert len(labels)==3
    rows=[0]*20
    for (a,x),(b,y),(d,z) in product(*labels):
        if not (a&b or a&d or b&d or x&y or x&z or y&z):
            rows[INDEX[a|b|d]] |= 1<<INDEX[63^(x|y|z)]
    return tuple(rows)

def mark(signs):
    return "".join("+" if s==1 else "-" for s in signs)

def solve(pattern,cache):
    first,second,third=[cache[q] for q in pattern]
    # Pack each (row,column) over all possible third relations.
    lookup=[[0]*20 for _ in MASKS]
    for k,(_,C) in enumerate(third):
        for j,row in enumerate(C):
            for i in bits(row):lookup[i][j]|=1<<k
    all_c=(1<<len(third))-1
    bad=Counter()
    missing=[]
    nbad=0
    for x,A in first:
        a=[[j for j in bits(r)] for r in A]
        for y,B in second:
            live=all_c
            for i,mid in enumerate(a):
                z=0
                for j in mid:z|=B[j]
                for j in bits(z):
                    live &= ~lookup[i][j]
                    if not live:break
                if not live:break
            if live:
                for k in bits(live):
                    t=third[k][0]
                    sig=mark(x[2:4]+y[2:4]+t[2:4])
                    bad[sig]+=1;nbad+=1
                    missing.append([x,y,t])
    return dict(pattern=pattern,checks=len(first)*len(second)*len(third),bad=nbad,
                slopes=dict(sorted(bad.items())),exceptions=missing)

def run():
    cache={q:[(x,relation(q,x))for x in parameters(q)]for q in (1,2,3)}
    assert [len(cache[q])for q in (1,2,3)]==[72,288,24]
    rec=dict(tables={q:dict(parameters=len(d),distinct=len({r for x,r in d}),
            fingerprint=hashlib.sha256(json.dumps(d).encode()).hexdigest())for q,d in cache.items()})
    for name,pattern in [("QY",(2,3,2)),("YY",(1,3,1)),("SS",(1,1,1)),("XZ",(2,1,2))]:
        r=solve(pattern,cache)
        print(name,r['checks'],r['bad'],len(r['slopes']),str(r["slopes"])[:189],file=sys.stderr,flush=True)
        rec[name]=r
    assert all(len(v["exceptions"])==v["bad"] for k,v in rec.items() if k!="tables")
    return rec
if __name__=="__main__":print(json.dumps(run(),sort_keys=True))

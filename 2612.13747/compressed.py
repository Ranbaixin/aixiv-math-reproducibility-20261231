"""Count by slope cases and recover mixed pairs algebraically.
The two finite obstruction lists were separately verified by boxes.py.
"""
from itertools import product,combinations
from pathlib import Path
from collections import Counter,defaultdict
import hashlib,sys,json
assert __debug__ and sys.flags.isolated
S=(-1,1)
F=(0,1,2)
P=list(product(S,S,S,F,S,F))
short=list(product(S,S,F))
N=len(P)**3
assert len(P)==144 and len(short)==12

def special_pairs():
    # Y is the exceptional axis. The internal group is in the fixed positive orientation.
    Q=[p for p in product(S,repeat=3) if p[0]*p[1]*p[2]==-1 and p!=(-1,-1,-1)]
    Y=[((t+u)%3,u,t) for t in F for u in S if (t,u)!=(1,1)]
    a=[((x[0],z[0]),(x[2],z[2])) for x in Q for z in Y if x[1]!=z[1]]
    b=[((v[0],w[0]),(v[2],w[2])) for v,w in combinations(Y,2) if all(i!=j for i,j in zip(v,w))]
    assert (len(a),len(b))==(8,2)
    return a,b

def view(v,pts,q):
    a,p,l,b,e,k=v
    if q==2:
        core,omitted=pts
        c=(l*omitted+b)%3
        return -a*core,-a*p*core,1,1,c,(e*c+k)%3,e
    free=(-sum(pts))%3
    c=(l*free+b)%3
    return 1,p,1,1,c,(e*c+k)%3,1

def formula(x,mid,z):
    a,p,l,b,e,k=x
    u,h=mid
    A,r,L,d,E,j=z
    delta=(-a*A*p*l)%3
    return (p==1 or r==1) and e==E==u==1 and l==L and (d-b)%3==delta and h==delta*(p!=r) and j==(k+h)%3

def special(obs):
    cases=[]
    hist=Counter()
    for q,t,ps in zip((2,1),("QY","YY"),special_pairs()):
        for l,r in ps:
            cases.append((obs[t],[view(x,l,q)for x in P],[view(x,r,q) for x in P]))
    solves=0
    qual=[]
    for mid in product(S,F):
        e,k=mid
        middle=(0,0,-1,-1,0,k,e)
        for i,x in enumerate(P):
            for j,z in enumerate(P):
                n=sum((u[i],middle,w[j]) in avoid for avoid,u,w in cases)
                hist[82-n]+=24 # 2*2*2*3 ignored parameters on Y
                solves+=1
                assert (n==10)==formula(x,mid,z)
                if n==10:qual.append((x,mid,z))
    assert sum(hist.values())==N
    return hist,dict(examined=solves,pinnedEquality=len(qual))

def rotation(t,i):
    return t[i:]+t[:i]

def recover(ax,ay,az,case):
    # The two removed outer core labels and two outer A labels determine the pair.
    a,l,b=ax
    A,L,B=az
    u,w,c,g,h=case
    X=(l*(c-b))%3
    Z=(L*(h-B))%3
    # Y -> Z shift -a*u; X -> Y shift -A*w.
    t=(Z+a*u)%3
    v=(X-A*w)%3
    if t==v or (t,Z)==(1,2) or (X,v)==(1,2):return False
    return (ay[2]-ay[1]*(t+v))%3==g

def uniform(obs):
    blocks=defaultdict(list)
    for x,y,z in obs["XZ"]:
        if x[2]!=1:continue
        assert x[2:4]==y[2:4]==z[2:4]==(1,1)
        def identify(t,e):return t[0]*t[1],e,(t[5]-e*t[4])%3
        for e in S:
            family=identify(x,x[6]),identify(y,e),identify(z,z[6])
            reduced=x[0],z[0],x[4],y[4],z[4]
            for i in F:blocks[rotation(family,-i)].append((i,reduced))
    hist=Counter()
    hist[82]=(12**3-len(blocks))*12**3
    maxgroups=0
    for family,watch in blocks.items():
        assert len(set(watch))==len(watch)
        maxgroups=max(maxgroups,len(watch))
        for values in product(short,repeat=3):
            n=sum(recover(*rotation(values,i),p)for i,p in watch)
            hist[82-n]+=1
    assert sum(hist.values())==N
    return hist,dict(nonempty=len(blocks),possibilities=len(blocks)*12**3,
                     maximumRetained=maxgroups)

def main():
    p=Path(__file__).parent
    raw=(p/"relations-01.json").read_bytes()
    oracle=json.loads((p/"boxes-01.json").read_bytes())
    assert hashlib.sha256(raw).hexdigest()==oracle["source"]
    doc=json.loads(raw)
    obs={k:{tuple(map(tuple,a)) for a in doc[k]["exceptions"]}for k in oracle["cases"]}
    assert not obs["SS"]
    for k,d in oracle["cases"].items():
        if k=="SS":continue
        permitted={"++--++","--++--"} if k!="XZ" else {"++++++","------"}
        assert set(d["slopes"])==permitted and d["failure"]==len(obs[k])
    h,a=special(obs)
    g,b=uniform(obs)
    total={s:6*h[s]+2*g[s]+56*N*(s==82) for s in set(h)|set(g)|{82}}
    assert sum(total.values())==576**3 and min(total)==72 and min(g)==73
    expected=json.loads((p/"spectrum-01.json").read_bytes())
    assert {str(i):v for i,v in total.items()}==expected["counts"]
    assert all({str(i):v for i,v in (h if len(set(sig))==2 else g).items()}==table
               for sig,table in expected["slopes"].items())
    print(json.dumps(dict(agrees=True,counts=total,exceptional=h,equal=g,
                          specialCheck=a,uniformCheck=b),sort_keys=True))
if __name__=="__main__":main()

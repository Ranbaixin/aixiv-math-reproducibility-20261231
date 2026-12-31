"""Class representatives of unmarked order eleven squares with three order five subsquares."""
from itertools import product,permutations
from collections import Counter
from math import prod
import sys,json
assert __debug__ and sys.flags.isolated
F=(0,1,2)
S=tuple(permutations(F))
H=tuple(product((1,-1),repeat=2))
linear=tuple((1,)+v for v in H)
L=tuple(product(range(4),repeat=6))
C=tuple(product(F,repeat=6))
def eps(h):
    return ((1,1,1),(1,)+H[h//4],(1,)+H[h%4])
def act(h,p,q):
    e=eps(h)
    ep=1 if (p[1]-p[0])%3==1 else -1
    a=ep*prod(v[q[0]]for v in e)
    t=tuple(ep*a*e[p[i]][q[0]]for i in F)
    u=tuple(ep*t[0]*e[p[0]][q[j]]for j in F)
    assert prod(t)==1 and u[0]==a
    z=tuple(tuple(ep*t[i]*u[j]*e[p[i]][q[j]]for j in F)for i in F)
    k=4*H.index(z[1][1:])+H.index(z[2][1:])
    assert eps(k)==z
    conv=[]
    for v in linear:
        g=a*v[q[0]]
        y=tuple(g*u[j]*v[q[j]]for j in F)
        conv.append((linear.index(y),g))
    ix=tuple(S.index(tuple(q[s[p.index(i)]]for i in F))for s in S)
    return k,ix,tuple(conv),t,u
def moves(h):
    for p in S:
        for q in S:
            k,ix,conv,t,u=act(h,p,q)
            yield (p,q,k,ix,conv,t,u)
def coords(l,ix,conv):
    return tuple(conv[l[j]][0] for j in ix),tuple(conv[l[j]][1] for j in ix)
def translate(l):
    return {tuple(sum(x*y for x,y in zip(linear[v],beta))%3 for v in l)
               for beta in product(F,repeat=3)}
def plus(c,d):
    return tuple((x+y)%3 for x,y in zip(c,d))
def table(l,sts):
    U=translate(l)
    assert len(U) in (3,9,27)
    used=set()
    for c in C:
        if c in used:continue
        points=set()
        autos=set()
        nfix=0
        for p,ix,g in sts:
            b=tuple((c[j]*r)%3 for j,r in zip(ix,g))
            if b not in points:
                points.update(plus(b,d)for d in U)
            if tuple((x-y)%3 for x,y in zip(c,b))in U:
                autos.add(p)
                nfix+=27//len(U)
        assert c in points and used.isdisjoint(points)
        assert len(points)*nfix==27*len(sts) and 6%len(autos)==0
        used.update(points)
        yield c,len(points),nfix,6//len(autos)
    assert len(used)==3**6
def classify():
    seen=set()
    for h in range(16):
        trans=list(moves(h))
        for l in L:
            if (h,l)in seen:continue
            o=set()
            fix=[]
            for p,q,k,ix,conv,t,u in trans:
                y,g=coords(l,ix,conv)
                if k==h and y==l:fix.append((p,ix,g))
                o.add((k,y))
            assert len(o)*len(fix)==36 and (h,l)in o
            assert seen.isdisjoint(o)
            seen.update(o)
            for c,count,nfix,ni in table(l,fix):
                w=len(o)*count
                assert w*nfix==36*27
                yield h,l,c,w,nfix,ni
    assert len(seen)==16*4**6
if __name__=="__main__":
    cnt=Counter()
    n=m=weight=0
    for i,(h,l,c,w,nfix,ni) in enumerate(classify()):
        print(i,h,*l,*c,w,nfix,ni)
        cnt[nfix]+=1
        n+=1;m+=ni;weight+=w
    assert weight==16*12**6
    print(json.dumps(dict(classes=n,isotopy=m,normal=weight,stab=dict(cnt)),sort_keys=True),file=sys.stderr)

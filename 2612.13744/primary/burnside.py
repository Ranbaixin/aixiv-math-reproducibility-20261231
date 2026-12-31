"""A Burnside count on the full unnormalised parameter set, independent of classes.py."""
from itertools import permutations, product
from math import prod
from collections import Counter
import json,sys
assert sys.flags.isolated and __debug__
D=(0,1,2)
axes=list(permutations(D))
signs=(1,-1)
forms=list(product([1],signs,signs))
def cycles(pi):
    left=set(range(len(pi)));ans=[]
    while left:
        z=j=min(left)
        row=[]
        while j in left:
            left.remove(j);row.append(j)
            j=pi[j]
        assert j==z
        ans.append(row)
    return ans
def rank(m):
    rows=[list(v) for v in m]
    count=0
    for j in D:
        inv=next((i for i in range(count,len(rows))if rows[i][j]%3),None)
        if inv is None:continue
        rows[count],rows[inv]=rows[inv],rows[count]
        a=rows[count]
        for i in range(count+1,len(rows)):
            b=rows[i]
            rows[i]=[(x-a[j]*b[j]*y)%3 for x,y in zip(b,a)]
        count+=1
    return count
def affine(z,pi,q,mul):
    # A stable six-tuple of normalised rows. Count compatible translations and constants jointly.
    def transported(v):
        return tuple(v[q[j]]*mul[j]*v[q[0]]*mul[0]for j in D)
    choices=[]
    for c in z:
        options=[]
        for w in forms:
            v=w
            for _ in c:v=transported(v)
            if v!=w:continue
            coef=1;row=[0]*3;v=w
            for i in c:
                # Run round the cycle in reverse: c_prev = g*c_cur + newrow.beta.
                g=mul[0]*v[q[0]]
                coef*=g
                v=transported(v)
                row=[(g*x+y)%3 for x,y in zip(row,v)]
            assert v==w
            options.append(tuple(row)if coef==1 else ())
        choices.append(options)
    s=0
    for constraints in product(*choices):
        m=[r for r in constraints if r]
        s+=3**(len(m)+3-rank(m))
    return s
def solve():
    result=[]
    for p in axes:
        parity=(-1)**sum(p[i]>p[j]for i in D for j in D if i<j)
        for q in axes:
            shifts=cycles([p[i]*3+q[j]for i in D for j in D])
            pi=[]
            for f in axes:
                dest=[0]*3
                for i in D:dest[p[i]]=q[f[i]]
                pi.append(axes.index(tuple(dest)))
            z=cycles(pi)
            fixed=0
            for v in product(signs,repeat=3):
                f=0
                for t in product(signs,repeat=3):
                    if prod(t)!=1:continue
                    valid=all(prod(parity*t[a//3]*v[a%3]for a in c)==1 for c in shifts)
                    if valid:f+=2**len(shifts)
                if f:fixed+=f*affine(z,pi,q,v)
            result.append((p,q,fixed))
    n=sum(a for _,_,a in result)
    m=sum(a for p,_,a in result if p==D)
    assert n%31104==m%5184==0
    return dict(main=n//31104,isotopy=m//5184,counts=result)
if __name__=="__main__":print(json.dumps(solve(),sort_keys=True))

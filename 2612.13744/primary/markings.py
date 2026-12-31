"""Compute the actions on extremal markings, and count by extensions along forbidden columns."""
import os,sys,json,hashlib
from pathlib import Path
from itertools import product,permutations
from functools import cache
p=Path(__file__).resolve().parent
assert __debug__ and sys.flags.isolated and sys.flags.dont_write_bytecode
sys.path.insert(0,str(p))
from check_examples import square
from classes import moves,F,S
R=range(11)
def sym(G,e):
    for p,q,k,ix,conv,t,u in moves(e):
        if k!=e:continue
        for b in product(F,repeat=3):
            def mac(i,x):
                if x<2:return x^int(t[i]<0)
                old,v=divmod(x-2,3)
                w=q.index(old)
                return 2+3*w+(u[w]*v+b[w])%3
            lookup=[[mac(i,x) for x in R]for i in F]
            def op(z):return tuple(lookup[i][z[p[i]]]for i in F)
            if any(op(g)not in G for g in G):continue
            assert {op(g)for g in G}==G
            yield dict(axes=p,layers=q,core=t,sign=u,offset=b,lookup=lookup)
def count(G,v=None):
    # Coefficient of the squarefree product of eleven symbols in a permanent.
    idx={(i,j):z for i,j,z in G}
    rows=[[(1<<c,1<<idx[r,c])for c in R if v is None or c!=v[r]]for r in R]
    @cache
    def f(A,B):
        r=A.bit_count()
        if r==11:return 1
        return sum(f(A|u,B|w)for u,w in rows[r]if not (A&u or B&w))
    ans=f(0,0);f.cache_clear();return ans
def main():
    pclass=(p/'class-01.txt').read_bytes()
    assert hashlib.sha256(pclass).hexdigest()=='3256acb6db8f96e8a74f306accaba8f5d09aaa36bc71ff417261ebcbac3c5ea6'
    summary=(p/'summary-01.json').read_bytes()
    assert hashlib.sha256(summary).hexdigest()=='8ce2f1520045efd04b587dbd03ba9f2bc2c04c5efdd9ce1c0e3d32678f8ddf2a'
    sel=json.loads(summary)['selected']
    out=[]
    for i in (58012,27383):
        _,h,*u=map(int,pclass.splitlines()[i].split())
        G=square(h,u[:6],u[6:12])
        n,l,lc,z,zc,sm,w,b=sel[str(i)]
        aut=list(sym(G,h))
        assert len(aut)==u[-2]
        T=tuple((w if i==58012 else b)>>(4*j)&15 for j in R)
        M=tuple(tuple(next(s for j,c,s in G if j==x and c==y)for y in R)for x in R)
        Y={(r,T[r],M[r][T[r]])for r in R}
        V=set()
        for a in aut:
            q=a['axes']
            B={tuple(a['lookup'][j][row[q[j]]]for j in F)for row in Y}
            assert B<=G and all({v[x]for v in B}==set(R)for x in F)
            V.add(tuple(v[1]for v in sorted(B)))
        assert count(G)==n
        D=l if i==58012 else z
        assert all(count(G,v)==D for v in V)
        out.append(dict(id=i,square=M,auto=aut,first=T,orbit=sorted(V),degree=D,multiplicity=lc if i==58012 else zc))
    return out
if __name__=='__main__':print(json.dumps(main(),sort_keys=True))

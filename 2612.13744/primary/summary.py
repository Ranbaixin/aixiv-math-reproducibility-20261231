"""Validate every row, track weighted extrema, check against the marked distribution."""
from pathlib import Path
from collections import Counter
from fractions import Fraction as Q
import json,hashlib,sys
assert __debug__ and sys.flags.isolated
counts={72:31104,73:48,74:38952,75:10440,76:65112,77:156384,78:144360,79:376056,80:774432,81:1610208,82:187895880}
def get(p):
    a=Path(p).read_bytes()
    return hashlib.sha256(a).hexdigest(),a.splitlines()
def summarise(table='census-01.txt',full=True):
    ver,C=get('class-01.txt')
    assert ver=='3256acb6db8f96e8a74f306accaba8f5d09aaa36bc71ff417261ebcbac3c5ea6'
    h,T=get(table)
    if full:assert len(T)==59475==len(C)
    hist=Counter();marked=Counter();rows=Counter();patterns=Counter()
    minima={};tot=Counter();scores={};m72=[]
    for j,line in enumerate(T):
        ix,n,lo,lc,hi,hc,S,a,z,*E=map(int,line.split())
        assert 0<=ix<len(C) and (not full or ix==j)
        k,g,*cols=map(int,C[ix].split())
        w,st,ni=cols[-3:]
        assert k==ix and 0<=g<16 and len(cols)==15
        assert all(0<=t<4 for t in cols[:6])and all(0<=t<3 for t in cols[6:12])
        assert w*st==972 and ni>0 and 6%ni==0
        for v in (a,z):
            assert v>>44==0 and {v>>i&15 for i in range(0,44,4)}==set(range(11))
        assert 24<=lo<=hi<n and 0<lc<=n and 0<hc<=n and S%2==0
        if lo==hi:assert lc==hc==n and S==lo*n
        else:
            assert lc+hc<=n
            t=S-lc*lo-hc*hi
            assert (n-lc-hc)*(lo+1)<=t<=(n-lc-hc)*(hi-1)
        assert len(E)==9 and all(v in counts for v in E)
        triple=[tuple(E[i:i+3]) for i in (0,3,6)]
        assert all(sorted(a)==list(a)for a in triple)
        for v in E:marked[v]+=w
        if any(v[0]!=v[-1]for v in triple):tot["unequalMarked"]+=1
        if 72 in E:
            assert sorted(E)==[72]*3+[82]*6
            m72.append(ix);tot['iso72']+=ni;tot['weight72']+=w
        hist[n]+=1;rows[st]+=1;patterns[tuple(v for tri in sorted(triple)for v in tri)]+=1
        tot.update(main=1,iso=ni,weight=w,transversals=n*w,disjointPairs=S*w//2)
        for name,r in [('transversals',n),('minDegree',lo),('maxDegree',hi),
                       ('degreeRange',hi-lo),('minFraction',Q(lo,n-1)),('meanDegree',Q(S,n)),
                       ('edgeDensity',Q(S,n*(n-1))),('pairs',S//2)]:
            for k,sgn in [('low',1),('high',-1)]:
                key=name+'_'+k
                if key not in minima or r*sgn<minima[key][0]*sgn:
                    minima[key]=(r,[])
                if r==minima[key][0]:minima[key][1].append(ix)
        scores[ix]=(n,lo,lc,hi,hc,S,a,z)
    if full:
        assert tot['main']==59475 and tot['iso']==351306 and tot['weight']==16*12**6
        assert {k:4*v for k,v in marked.items()}=={k:9*v for k,v in counts.items()}
        assert len(m72)==28 and tot['iso72']==168
    extrema={k:dict(value=str(t),ids=ids)for k,(t,ids)in minima.items()}
    check=sorted({i for t,ids in minima.values()for i in ids[:3]})
    return dict(classTable=ver,census=h,totals=dict(tot),extrema=extrema,marked=dict(marked),minimizers=m72,
        distribution=dict(hist),patterns={' '.join(map(str,k)):v for k,v in patterns.items()},
        check=check,selected={k:scores[k]for k in check})
if __name__=='__main__':
    report=summarise()
    print(json.dumps(report,sort_keys=True))

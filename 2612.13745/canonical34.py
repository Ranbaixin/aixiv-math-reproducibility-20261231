"""A second route to the 390 classes. No stored array, orbit list, or earlier check is read.
Use a fixed old square and put the four losses on axis zero. Build the boards by
exact cover and use only the simultaneous action on the six new letters.
"""
from itertools import permutations,combinations,product
from functools import lru_cache
from collections import Counter
import hashlib,sys,json
assert __debug__ and sys.flags.isolated and sys.flags.dont_write_bytecode
V=range(6);I=range(5)
old=['03412','41023','30241','24130','12304']
L=[[int(x)for x in s]for s in old]
cuts=[{0,1},{0,2},{3,4}]
squares=[(i,j,L[i][j])for i,j in product(I,repeat=2)if i!=j]
points=[(a,b)for a,b in combinations(squares,2)if all(x!=y for x,y in zip(a,b))]
assert len(points)==100
def even(a,b):
    return sum(x in c for u in (a,b)for c,x in zip(cuts,u))%2==0
critical=[(a,b)for a,b in points if even(a,b) and {a[0],b[0]}==cuts[0]]
assert sum(even(a,b)for a,b in points)==38 and len(critical)==4
H=[p for p in permutations(V)if len({p[x]//3 for x in range(3)})==1]
maps=[[p for p in permutations(I)if {p[x]for x in c}=={0,1}]for c in cuts]
def cover(s):
    if len(s)==5:
        yield s
        return
    for g in H:
        if g[0]==len(s)+1 and all(g[j]!=j and all(g[j]!=f[j]for f in s)for j in V):
            yield from cover(s+(g,))
boards=list(cover(()))
assert len(set(boards))==len(boards)==48
def act(h,B):
    def rename(g):return tuple(h[g[h.index(i)]]for i in V)
    moved=[rename(g)for g in B]
    return boards.index(tuple(sorted(moved))),tuple(f[0]-1 for f in moved)
A=[[act(h,b)for b in boards]for h in H]
def orbits(J):
    free=set(range(48))
    for i in range(48):
        if i not in free:continue
        images={A[h][i][0]for h in J}
        assert images<=free
        free-=images
        yield i,tuple(h for h in J if A[h][i][0]==i)
    assert not free
def triples():
    for i,U in orbits(range(len(H))):
        for j,W in orbits(U):
            for k,Z in orbits(W):yield (i,j,k),Z
@lru_cache(None)
def choices(i,exclude):
    p,q,r=[f for j,f in enumerate(boards[i])if j not in exclude]
    edges=set()
    for x,y,z in permutations(V,3):
        u,v,w=p[x],q[y],r[z]
        if len({u,v,w})==3:
            edges.add(((1<<x)|(1<<y)|(1<<z),(1<<u)|(1<<v)|(1<<w)))
    return tuple(sorted(edges))
mix=[(i,j)for i in range(2)for j in range(2,5)]
@lru_cache(None)
def demand(i,j,q):
    return {(63^v,63^x)for x,y in choices(i,(0,1))
            for t,v in choices(j,q)if y+t==63 and not(y&t)}
@lru_cache(None)
def last(k):
    return [set(choices(k,p))for p in mix]
def possible(i,j,k):
    return sum(1<<(a*6+b)for a,q in enumerate(mix)for b,w in enumerate(last(k))
               if demand(i,j,q).isdisjoint(w))
def mask(u,v):
    def pair(a,b,i,g):
        return mix.index(tuple(sorted((g[a[i]],g[b[i]]))))
    z=sum(1<<(6*pair(a,b,1,u)+pair(a,b,2,v))for a,b in critical)
    assert z.bit_count()==4
    return z
restrictions={mask(u,v):(u,v)for u,v in product(maps[1],maps[2])}
assert len(restrictions)==144
def generate():
    n=t=0
    reps=[]
    multiplicity=Counter()
    for j,Z in triples():
        n+=1
        t+=72//len(Z)
        w=possible(*j)
        if w.bit_count()<4:continue
        D={(g,u,v)for key,(u,v)in restrictions.items()if key&w==key for g in maps[0]}
        for a in sorted(D):
            if a not in D:continue
            def move(h):
                return tuple(tuple(A[h][b][1][x]for x in g)for b,g in zip(j,a))
            S={move(h)for h in Z}
            assert min(S)==a and S<=D
            D-=S
            mult=72*len(S)//len(Z)
            multiplicity[mult]+=1
            reps.append((j,a,mult))
        assert not D
    assert t==48**3
    return reps,dict(orbits=n,ordered=t,main=len(reps),multiplicities=sorted(multiplicity.items()),
                     labelledAtAxisZero=sum(mult for _,_,mult in reps))
def square(j,lab):
    main=[[None]*11 for _ in range(11)]
    for x,y in product(I,repeat=2):main[x][y]=L[x][y]
    for x in V:main[5+x][5+x]=5+x
    for i,h in enumerate(lab):
        for a,g in enumerate(h):
            for x,y in enumerate(boards[j[i]][g]):
                u,v=(a,x+5,y+5),(3-i)%3
                r,c,s=u[v:]+u[:v]
                assert main[r][c] is None
                main[r][c]=s
    assert all(sorted(r)==list(range(11))for r in main+list(zip(*main)))
    return main
def subcheck(M):
    # A candidate column set must be invariant under the permutation
    # comparing the first two rows of a subsquare.
    labels=tuple(range(11))
    found=set()
    for a,b in combinations(labels,2):
        step=[M[b].index(z)for z in M[a]]
        left=set(labels)
        cand=[()]
        while left:
            c=left.pop()
            path=[c]
            x=step[c]
            while x!=c:
                left.remove(x)
                path.append(x)
                x=step[x]
            cand += [t+tuple(path)for t in cand if len(t)+len(path)<=5]
        for v in cand:
            if len(v)!=5:continue
            T={M[a][i]for i in v}
            W=tuple(j for j in labels if all(M[j][i]in T for i in v))
            if len(W)>=5:
                found.add((W,tuple(sorted(v)),tuple(sorted(T))))
    assert found=={(tuple(I),)*3}
def check_array(M):
    # Select two off-diagonal cells in the old square relative to each
    # possible old transversal. All three choices share the same six new cells.
    subcheck(M)
    alts=[tuple(enumerate(p))for p in permutations(I)if len({L[i][p[i]]for i in I})==5]
    assert len(alts)==3
    allcells=list(product(I,repeat=2))
    legal=[(x,y)for x,y in combinations(allcells,2)if x[0]!=y[0] and x[1]!=y[1]
           and M[x[0]][x[1]]!=M[y[0]][y[1]]]
    assert len(legal)==150
    masks=[[(1<<j)|(1<<(11+t))for j,t in enumerate(r)]for r in M]
    new=[[masks[i][j]for j in range(11)if i!=j]for i in range(5,11)]
    end=(1<<22)-1
    suffix={0:1}
    for row in new:
        tmp={}
        for prefix,c in suffix.items():
            for b in row:
                if prefix&b:continue
                z=prefix|b
                tmp[z]=tmp.get(z,0)+c
        suffix=tmp
    R=[r[5:]for r in masks[:5]]
    costs={}
    for x,y in legal:
        base=masks[x[0]][x[1]]|masks[y[0]][y[1]]
        p,q,r=[R[i]for i in I if i not in (x[0],y[0])]
        val=0
        for a in p:
            u=base|a
            for b in q:
                if u&b:continue
                v=u|b
                for c in r:
                    if not v&c:val+=suffix.get(end^(v|c),0)
        costs[x,y]=val
    out=[]
    for t in alts:
        C=Counter(n for (x,y),n in costs.items()if x not in t and y not in t)
        assert sum(C.values())==100
        out.append((100-C[0],sum(k*v for k,v in C.items())))
    assert out[0][0]==34 and min(w[0]for w in out[1:])>34
    return out
def encoded(j,g):
    return [j,[''.join(map(str,a))for a in g]]
def check(R,window=lambda:None):
    for j,g,w in R:
        window()
        M=square(j,g)
        yield encoded(j,g)+[w,check_array(M)]
def summary(D):
    return dict(main=len(D),isotopy=6*len(D),distribution=sorted(Counter(t[-1][0][1]for t in D).items()),
       alt=sorted(Counter(t[-1][i][0]for t in D for i in (1,2)).items()),
       uniqueIndicators=sorted(set(t[-1][0][0]for t in D)),
       checksum=hashlib.sha256(json.dumps(D,separators=(',',':')).encode()).hexdigest())
if __name__=='__main__':
    R,s=generate()
    data=list(check(R))
    print(json.dumps(dict(generation=s,computed=summary(data)),indent=1))

"""Small certificates for the three-translation subcase. Python 3.10+, stdlib only."""
from collections import Counter
from itertools import permutations as perm, combinations as choose, product
from functools import lru_cache
import json

assert __debug__
AXES=tuple(perm(range(3)))
LABELS=range(5)
S5=tuple(perm(LABELS))
DIGITS=(1,2,3,4,5)
TWO=tuple(choose(DIGITS,2))
PLUS=tuple(sorted(set(perm((35,14,14))) | set(perm((35,14,23)))))
MINUS=tuple(tuple(10*(6-p%10)+6-p//10 for p in triple) for triple in PLUS)
EXCEPTION=set(PLUS+MINUS)


def weights():
    # Directly compose sparse transition relations, with multiplicities.
    # No quotient of the three-subsets by a symmetry group.
    sub=[p for p in range(64) if p.bit_count()==3]
    arc={}
    for a,b in TWO:
        for x in sub:
            row=Counter()
            points=[i for i in range(6) if x>>i&1]
            for shifts in perm(set(DIGITS)-{a,b}):
                ends=sum(1<<j for j in {(u+d)%6 for u,d in zip(points,shifts)})
                if ends.bit_count()==3:
                    row[63^ends]+=1
            arc[10*a+b,x]=row
    totals=Counter()
    for i,j in product(sorted({p for p,x in arc}),repeat=2):
        tmp=Counter()
        for x in sub:
            for y,b in arc[i,x].items():
                for z,c in arc[j,y].items():
                    tmp[x,z]+=b*c
        for a,b in TWO:
            k=10*a+b
            totals[i,j,k]=sum(f*arc[k,z][x] for (x,z),f in tmp.items())
    odd={t for t in totals if sum(p//10+p%10 for p in t)%2}
    assert len(totals)==1000 and len(odd)==504 and len(EXCEPTION)==18
    assert not odd & EXCEPTION and {k for k,v in totals.items() if not v}==odd|EXCEPTION
    return totals


def lifts(t):
    # Order the two cells by increasing first coordinate.
    for b,c in product(range(2),repeat=2):
        yield tuple(tuple(divmod(p,10)[a^i] for p,i in zip(t,(0,b,c))) for a in range(2))


def clash(pair,other):
    # A pair of distinct triples cannot agree on any two coordinates.
    return any(sum(x==y for x,y in zip(a,b))==2 for a in pair for b in other)


def packing():
    choices=[tuple(lifts(t)) for t in PLUS+MINUS]
    allows=[[[sum(1<<j for j,p in enumerate(row) if not clash(u,p))
              for row in choices] for u in group] for group in choices]
    possible=Counter()
    example=None
    def step(i,chosen,live):
        nonlocal example
        if len(chosen)+9-i<7:
            return
        if i==9:
            count=sum(bool(x) for x in live[9:])
            possible[len(chosen),count]+=1
            if len(chosen)==9 and count==3:
                supp=list(chosen)+[(j,(live[j]&-live[j]).bit_length()-1)
                                   for j in range(9,18) if live[j]]
                picks=[choices[j][b] for j,b in supp]
                if all(not clash(p,q) for p,q in choose(picks,2)):
                    example=[''.join(map(str,x)) for x in sorted(set(sum(picks,())))]
            return
        step(i+1,chosen,live)
        for k in range(4):
            if live[i]>>k&1:
                step(i+1,chosen+[(i,k)],[x&y for x,y in zip(live,allows[i][k])])
    step(0,[],[15]*18)
    assert max(p+q for p,q in possible)==12
    assert {p:max(q for i,q in possible if i==p) for p in (7,8,9)}=={7:4,8:3,9:3}
    assert example
    return {"buckets":sorted([p,q,n] for (p,q),n in possible.items()),"sharp":example}


def squares():
    def build(rows):
        i=len(rows)
        if i==5:
            yield rows
            return
        for row in S5:
            if row[i]==i and all(len(set(col))==i+1 for col in zip(*rows,row)):
                yield from build(rows+(row,))
    return list(build(()))


CUTS=((3,3,3),(3,3,5),(3,3,12),(3,5,6),(3,5,9),(3,6,12),(3,5,24))


def cut_orbits():
    orbits=[]
    pool=set()
    for e in CUTS:
        orb=set()
        for tau in S5:
            g=[sum(1<<tau[i] for i in LABELS if m>>i&1) for m in e]
            orb.update(perm(g))
        assert not pool & orb
        pool.update(orb)
        orbits.append(len(orb))
    assert len(pool)==1000
    return orbits


def pairs(Q,diag=tuple(LABELS)):
    points=[(i,j,Q[i][j]) for i,j in product(LABELS,repeat=2) if j!=diag[i]]
    legal=[tuple((1<<i)|(1<<j) for i,j in zip(u,v))
           for u,v in choose(points,2) if all(i!=j for i,j in zip(u,v))]
    assert len(legal)==len(set(legal))==100
    return legal


def filtered(tags,legal):
    return [pair for pair in legal if sum((p&t).bit_count() for t,p in zip(tags,pair))%2==0]


@lru_cache(None)
def templates(t):
    # Place 3 and 2. Fix 1 before 5. Inversion reverses the resulting word.
    even=[i for i in LABELS if t>>i&1]
    odd=[i for i in LABELS if not t>>i&1]
    ans=[]
    for mid in odd:
        one,five=[i for i in odd if i!=mid]
        for two,four in perm(even):
            label=(one,two,mid,four,five)
            mask=[1<<i for i in label]
            classes={}
            for pos,num in enumerate((35,14,23,13,25,34)):
                a,b=divmod(num,10)
                classes[mask[a-1]|mask[b-1]]=pos
            assert len(classes)==6
            ans.append((label,classes))
    assert len(ans)==6
    return ans


def local(labels,cells):
    tally=[0]*4
    for p,q,r in cells:
        x=labels[0][1].get(p)
        y=labels[1][1].get(q)
        z=labels[2][1].get(r)
        if x is None or y is None or z is None:
            continue
        if sorted((x%3,y%3,z%3)) not in ([0,1,1],[0,1,2]):
            continue
        i,j,k=x//3,y//3,z//3
        tally[(i^j)+2*(i^k)]+=1
    return tally


def old_transversals(Q,E):
    result=[]
    for pi in S5:
        syms={Q[i][j] for i,j in enumerate(pi)}
        if len(syms)==5:
            result.append([''.join(map(str,pi)),len(filtered(E,pairs(Q,pi)))])
    return result


def evaluate(Q,E,weights):
    cells=filtered(E,pairs(Q))
    M=len(cells)
    if M>=44:
        return M,None
    hist=Counter()
    equal=[]
    for templates3 in product(*(templates(e) for e in E)):
        H=local(templates3,cells)
        hist.update(H)
        for b,h in enumerate(H):
            if M-h!=31:
                continue
            lab=tuple(t[::-1] if i and b>>(i-1)&1 else t
                      for i,(t,c) in enumerate(templates3))
            def number(t,v):
                a,c=sorted(t.index(i)+1 for i in LABELS if v>>i&1)
                return 10*a+c
            # Verify each new equality witness from the full transition counts.
            counts=Counter(weights[tuple(number(t,v)for t,v in zip(lab,row))]
                           for row in pairs(Q))
            assert counts[0]==69
            equal.append(dict(word=[''.join(map(str,t))for t in lab],
                              avoiding=sum(w*n for w,n in counts.items()),counts=dict(counts)))
    assert sum(hist.values())==864 and M-max(hist)>=31
    detail=dict(square=[''.join(map(str,t)) for t in Q],M=M,
                high=max(hist),hist=dict(hist),equal=equal)
    if equal:
        detail["transversals"]=old_transversals(Q,E)
        assert E==(3,5,24) and sorted(x[1] for x in detail["transversals"])==[38,44,44]
        assert all(x["word"][2][2]!='0' for x in equal)
    return M,detail


def solve():
    w=weights()
    lemma=packing()
    Q=squares()
    assert len(Q)==len(set(Q))==48
    rows=[]
    for tag,n in zip(CUTS,cut_orbits()):
        small=[]
        profile=Counter()
        for q in Q:
            m,t=evaluate(q,tag,w)
            profile[m]+=1
            if t:
                small.append(t)
        rows.append(dict(tag=tag,size=n,distribution=dict(profile),low=small))
    low=[x for t in rows for x in t["low"]]
    assert Counter(x["M"] for x in low)=={38:2,40:6,42:6}
    assert Counter(x["avoiding"] for t in low for x in t["equal"])=={1764:4,1644:4}
    return dict(weights=dict(Counter(w.values())),packing=lemma,cuts=rows)


if __name__=="__main__":
    print(json.dumps(solve(),indent=2,sort_keys=True))

"""A finite check of the two signed bounds on five letters, separate from the shift labels."""
from itertools import permutations,combinations,product
from collections import Counter
import sys,json
assert __debug__ and sys.flags.isolated and sys.flags.dont_write_bytecode
S=tuple(range(5))
positions=list(combinations(S,2))
def label(p):return ''.join(map(str,p))
rows=[[p for p in permutations(S)if p[i]==i and all(j==i or p[j]!=j for j in S)]for i in S]
assert list(map(len,rows))==[9]*5
def orthogonal(A):
    if len(A)==5:yield A
    else:
        for row in rows[len(A)]:
            if all(row[j]!=u[j] for u in A for j in S):yield from orthogonal(A+[row])
def legal(A):
    D=[(i,j,A[i][j])for i,j in product(S,repeat=2)if i!=j]
    assert all(len(set(t))==3 for t in D)
    result=[]
    for p,q in combinations(D,2):
        if all(i!=j for i,j in zip(p,q)):
            result.append(tuple(tuple(sorted(r))for r in zip(p,q)))
    assert len(result)==len(set(result))==100
    return result
def orbit(C):
    return {a for f in permutations(S)
       for a in permutations([tuple(sorted((f[i],f[j])))for i,j in C])}
def analyse(C,L):
    D=[p for p in L if sum(k in t for r,t in zip(p,C)for k in r)%2==0]
    after=[sum(p[i]!=C[i]for p in D)for i in range(3)]
    return (len(D),*after)
def run():
    A=list(orthogonal([]))
    assert len(A)==48
    P=[legal(L)for L in A]
    trips=set(product(positions,repeat=3))
    data=[]
    for w in ('010101','010102','010123','010212','010203','011223','010234'):
        C=tuple(tuple(map(int,w[i:i+2]))for i in (0,2,4))
        u=orbit(C)
        assert C in u and u<=trips
        trips-=u
        cases=[analyse(C,L)for L in P]
        lo=min(m for m,*_ in cases)
        v=min(min(t)for _,*t in cases)
        assert v>=34 and lo>=38
        near=[(list(map(label,Q)),stat)for Q,stat in zip(A,cases)if min(stat)==34]
        assert all(t[0]==38 for _,t in near)
        cnt=Counter(m for m,*_ in cases)
        data.append(dict(shape=w,orbit=len(u),minM=lo,afterDeletion=v,profile=cnt,equality=near))
    assert not trips
    return data
if __name__=='__main__':print(json.dumps(run(),indent=1))

"""Verify the newly generated tables without importing existing code or reading reference rows."""
import collections
import functools
import hashlib
import itertools
import json
import sys
from pathlib import Path

assert __debug__ and sys.flags.isolated
P = tuple(itertools.permutations(range(3)))
B = tuple(itertools.product(range(3), repeat=3))
F = tuple(itertools.product((1, -1), repeat=3))
D = [d for d in F if d[0]*d[1]*d[2] == 1]
A = [(2+3*j+x,)*3 for j in range(3) for x in range(3)]
core = [(r, c, 1^r^c) for r in (0, 1) for c in (0, 1)]

def hashbytes(b):
    return hashlib.sha256(b).hexdigest()

def canonical(data):
    return (json.dumps(data, separators=(',', ':'), sort_keys=True)+'\n').encode()

def fixed_check():
    lines = Path('fixed.txt').read_text().splitlines()
    assert len(lines) == 37
    table = {}
    for line in lines[:-1]:
        p, q, n = line.split()
        assert (p, q) not in table
        table[p, q] = int(n)
    assert lines[-1] == 'total 59475 351306 31104'
    assert sum(table.values()) == 31104*59475
    assert sum(n for (p, q), n in table.items() if p=='012') == 5184*351306
    values = [[1818464256,870912,46656],[5971968,995328,10368],[124416,10368,373248]]
    def kind(p):
        assert sorted(p)==list('012')
        return {3:0, 1:1, 0:2}[sum(a==b for a,b in zip('012',p))]
    assert all(n == values[kind(p)][kind(q)] for (p, q), n in table.items())
    return {'pairs':len(table), 'fixedPointSumsByCycleType':values, 'groupOrder':31104}

def reconstruct(a):
    # Transcribe the 4 + 9 + 54 + 54 cells of the paper. A second encoding
    # gives a digest of each set of cells and its counts.
    cells = core + A
    for i in range(3):
        for f in range(3):
            start = 2 + 3*f
            sign = -1 if i*f and a[1] & (1 << (6-2*i-f)) else 1
            for t in (0, 1):
                step = sign if not t else -sign
                for j in range(3):
                    v = t, start+j, start+(j+step)%3
                    cells.append(v[3-i:]+v[:3-i])
    for perm, s, c in zip(P, a[2:8], a[8:14], strict=True):
        l = -1 if s&2 else 1
        h = -1 if s&1 else 1
        for b in range(3):
            for k in range(3):
                z = 2 + (c-l*b-h*k)%3, 5+b, 8+k
                cells.append((z[perm[0]], z[perm[1]], z[perm[2]]))
    cells.sort()
    assert len(cells) == 121
    assert all(11*r+c==j for j,(r,c,_) in enumerate(cells))
    return cells

def avoidance(grid, forbid):
    @functools.cache
    def rec(cols, symbols):
        i=cols.bit_count()
        if i==11:
            return 1
        total=0
        for j,v in enumerate(grid[i]):
            if j!=forbid[i] and not cols>>j&1 and not symbols>>v&1:
                total+=rec(cols|1<<j,symbols|1<<v)
        return total
    count=rec(0,0)
    rec.cache_clear()
    return count

def physical_stabilizers(cells, grid, marks):
    # Test the transformations on cells and recorded marks, separately from
    # the normalized parameter action.
    stabs=[]
    for q in P:
        for a in F:
            for b in B:
                mapping=[0]*11
                for j in range(3):
                    for z in range(3):
                        mapping[2+3*q[j]+z] = 2+3*j+(a[j]*z+b[j])%3
                positive=[0,1]+mapping[2:]
                negative=[1,0]+mapping[2:]
                for d in D:
                    f,g,h=[positive if t==1 else negative for t in d]
                    for p in P:
                        if all(grid[f[v[p[0]]]][g[v[p[1]]]]==h[v[p[2]]] for v in cells):
                            by_mark=[]
                            for mark in marks:
                                out=[None]*11
                                for i,j in enumerate(mark):
                                    v=i,j,grid[i][j]
                                    out[f[v[p[0]]]]=g[v[p[1]]]
                                by_mark.append(marks.index(tuple(out)))
                            stabs.append((p,q,d,a,b,by_mark))
    return stabs

def endpoint(i, a, b, cells):
    assert i in [58012,27383]
    grid=[tuple(s for _,_,s in cells[11*k:11*k+11]) for k in range(11)]
    left=i==58012
    rows = ('103426759A8 01423756A89 432018A9567 2413098A756 32014A98675 768A9510234 57A98061342 6598A107423 9A675342801 A8567234190 8975642301A' if left else
            '103426759A8 01423756A89 4320189A567 241309A8675 32014A89756 76A98501234 578A9160342 6598A017423 A9765423810 8A657342091 9857623410A')
    assert rows.split()==[''.join(format(x,'X') for x in row) for row in grid]
    expected=['8910A376245','89A10725436','9A810276354'] if left else ['4103256789A']
    assert b[1:7]==([5901,1668,3,3774,3,12853956] if left else [8514,2855,1,5446,1,26808042])
    marks=[tuple(int(x,16) for x in s) for s in expected]
    assert len(marks)==b[3 if left else 5]
    assert all(len(set(t))==len({grid[r][c] for r,c in enumerate(t)})==11 for t in marks)
    assert avoidance(grid, [-1]*11)==b[1]
    degrees=[avoidance(grid,t) for t in marks]
    assert all(n==b[2 if left else 4] for n in degrees)
    stabs=physical_stabilizers(cells,grid,marks)
    assert len(stabs)==len(marks)==a[15]
    assert 6//len({s[0] for s in stabs})==a[16]
    assert sorted(s[-1][0] for s in stabs)==list(range(len(marks)))
    assert all(sum(s[-1][j]==j for s in stabs)==1 for j in range(len(marks)))
    if left:
        assert any(p==q==(1,2,0) and d==z==(-1,1,-1) and v==(0,1,2) and all(k!=j for j,k in enumerate(img))
                   for p,q,d,z,v,img in stabs)
    return {'row':i,'count':b[1], 'avoidance':degrees, 'stabilizers':len(stabs),
            'markedStabilizers':1, 'markedIsotopyClasses':6, 'witnessAction':[s[-1] for s in stabs]}

def main():
    report={'fixed':fixed_check(), 'endpoints':[]}
    track=hashlib.sha256()
    orb=hashlib.sha256()
    graph=hashlib.sha256()
    selected=hashlib.sha256()
    counters=collections.Counter()
    marked=collections.Counter()
    orbit_sizes=collections.Counter()
    histograms={k:[] for k in ('n','e','low','high')}
    patterns=set()
    squares=set()
    with open('independent-orbits.tsv','rb') as orbits, open('independent-graphs.tsv','rb') as graphs:
        for i,(line1,line2) in enumerate(zip(orbits,graphs,strict=True)):
            a=list(map(int,line1.split()))
            b=list(map(int,line2.split()))
            assert a[0]==b[0]==i and len(a)==17 and len(b)==18
            w,r,index=a[14:]
            assert w*r==972 and index in (1,2,3,6)
            orbit_sizes[(w,r,index)]+=1
            n,lo,mlo,hi,mhi,e2=b[1:7]
            assert 0<lo<=hi<n and e2%2==0 and 0<min(mlo,mhi)<=n
            e=e2//2
            for k,v in zip(histograms,(n,e,lo,hi)):
                histograms[k].append(v)
            for x in b[9:]:
                marked[str(x)]+=w
            counters.update(normal=w,iso=index,weightedN=n*w,weightedE=e*w,with72=int(72 in b[9:]))
            patterns.add(tuple(b[9:]))
            cells=reconstruct(a)
            for t in b[7:9]:
                choices=[(t>>(4*k))&15 for k in range(11)]
                assert t<2**44 and sorted(choices)==list(range(11))
                assert len({cells[11*k+c][-1] for k,c in enumerate(choices)})==11
            if i in (27383,58012):
                report['endpoints'].append(endpoint(i,a,b,cells))
            digest=hashbytes(json.dumps(cells).encode())
            squares.add(digest)
            track.update(canonical([i,digest,b[1:7],b[9:]]))
            orb.update(line1.replace(b'\t',b' '))
            graph.update(line2.replace(b'\t',b' '))
            selected.update(f"{b[7]} {b[8]}\n".encode())
    assert len(squares)==i+1==59475
    ends={}
    for k,v in histograms.items():
        x=min(v)
        y=max(v)
        assert v.count(x)==v.count(y)==1
        ends[k]=[v.index(x),v.index(y),x,y]
    report.update(summary=ends,total=i+1,nDistinct=len(set(histograms['n'])),weighted=dict(counters),marked=dict(marked),
                  markedPatterns=len(patterns),rowSummary=track.hexdigest(),classes=orb.hexdigest(),census=graph.hexdigest(),
                  witnesses=selected.hexdigest(),orbitDistribution=[[*k,n] for k,n in sorted(orbit_sizes.items())],
                  formal=False,normalFormProved=False,external=False)
    with open('fresh.json','x') as out:
        print(json.dumps(report,indent=2,sort_keys=True),file=out)
    print(json.dumps({k:v for k,v in report.items() if k!='orbitDistribution'},sort_keys=True))

if __name__=='__main__':
    main()

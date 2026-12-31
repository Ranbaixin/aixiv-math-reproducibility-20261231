"""Local obstructions over F3. Generate only exceptional triples."""
from itertools import product
from pathlib import Path as P
from collections import Counter
from hashlib import sha256
import json,sys
assert sys.flags.isolated and __debug__ and sys.flags.dont_write_bytecode
Z=range(3);S=(-1,1)
def form(k,u,v,c,h,e,omega,s=1):
    # Undo multiplication of all layer-one labels by omega.
    if k==1:e=omega
    return (u,omega*v,s*omega,s*omega,omega*c%3,h%3,e*omega)
def yz(k):
    tau=k-1
    for l in S:
        for u,v,U,V in product(S,repeat=4):
            if k==1 and (u!=1 or U!=1):continue
            for a,b in product(S,repeat=2):
                for H in Z:
                    if not ((a+H)%3 and (b-H)%3):continue
                    if k==1:
                        ef=[(1,1)] if ((not H and v==V==1)or(H and v!=V))else []
                    elif not H and a==-b:ef=[(-1,1),(1,-1)]
                    else:ef=[(1,1)]
                    L=u-V;N=v-U
                    for e,f in ef:
                        for p,x in product(Z,repeat=2):
                            r=p-a-tau*L
                            z=x-b-tau*N
                            h=H-tau*(L-N)
                            yield (form(k,u,v,x,p,e,l),form(3,0,0,0,h,1,l,-1),form(k,U,V,z,r,f,l))
def xz():
    for l,u,v,U,V in product(S,repeat=5):
        if (u+U-v-V)%3:continue
        for y,q in product(Z,repeat=2):
            if not (q+y)%3 or not (q+y-u-U)%3:continue
            yield (form(2,u,v,u-q,v-y,1,l),form(1,1,1,y,q,1,l),form(2,U,V,V-q,U-y,1,l))
def main():
    b=(P(__file__).parent/'relations-01.json').read_bytes()
    assert sha256(b).hexdigest()=='f36bc0d42d8ad50a056e29a2e53e0909e3846bcd45e62bb809600a34ad190eb5'
    obj=json.loads(b)
    assert set(obj.pop("tables"))=={"1","2","3"} and set(obj)=={"QY","SS","XZ","YY"}
    assert {k:r["bad"]for k,r in obj.items()}=={"QY":2304,"SS":0,"XZ":60,"YY":144}
    print(sorted((k,obj[k]['bad'])for k in obj))
    for k,v in obj.items():
        count=v["bad"]
        rows={2304:lambda:yz(2),144:lambda:yz(1),0:tuple,60:xz}[count]()
        a=list(rows)
        g=set(a);e={tuple(map(tuple,r))for r in v["exceptions"]}
        print(k,len(a),len(g),len(e),len(g-e),len(e-g),next(iter(g-e),None))
        assert len(a)==len(g)==count and e==g
    print("match",sha256(b).hexdigest())
if __name__=='__main__':main()

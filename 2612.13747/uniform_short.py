"""Uniform slopes. Small sign table and projection from local to global data."""
from itertools import product
from collections import Counter
from pathlib import Path as P
import sys,json,hashlib
assert __debug__ and sys.flags.isolated and sys.dont_write_bytecode
S=(-1,1);T=range(3)
def turn(t,i):return t[i:]+t[:i]
def state(s,l):
 return ''.join('+'if x==1 else '-'for x in s+l)
def lines(s,l):
 total=sum(l)
 for i in T:
  a,b,A=turn(s,i);x,y,z=turn(l,i)
  for r,t in ((1,1),(1,-1),(-1,1)):
   h=x+z-y+(x+a)*r+(z-A)*t
   d=(1+t)*z-(1+r)*x+a*r+A*t
   yield '-'if h%3 else ('o'if not d%3 else 'x')
def classify():
 counts=Counter();present=Counter()
 for u,U,v,V,y,q,e in product(S,S,S,S,T,T,S):
  if (u+U-v-V)%3 or (q+y-u-U)%3==0 or (q+y)%3==0:continue
  k=(q-y+v-u)%3
  assert k==(q-y+U-V)%3
  g=((u*v,1,k),(1,e,(q-e*y)%3),(U*V,1,k))
  for i in T:
   f=turn(g,i);counts[f]+=1
 for f,n in counts.items():
  m=tuple(sum(x[j]<0 for x in f)for j in (0,1))
  present[m,n]+=1
 assert present=={((0,0),18):3,((0,1),3):18,((2,0),2):18,((2,1),2):18}
 return sorted([*m,n,c]for (m,n),c in present.items())
def extremes():
 for a,l,b in product(S,S,T):
  hist=Counter()
  for d in S:
   for r,t in ((1,1),(1,-1),(-1,1)):
    u=r*d;U=t*d
    x=(b+l*(d+u))%3;z=(b+l*(d+U))%3
    p=(z+a*u)%3;q=(x-a*U)%3
    if (p+q+b-l*d)%3:continue
    assert p!=q
    hist['hit' if (p,z)==(1,2)or(x,q)==(1,2)else 'ok']+=1
  assert hist['ok']==(2 if b==(2 if l==a else 1)else 3) and sum(hist.values())==4
  yield [a,l,b,hist['ok']]
def main():
 table={}
 for a in ((1,1,1),(1,1,-1)):
  for l in product((1,-1),repeat=3):
   v=''.join(lines(a,l))
   u=v.count('x');w=v.count('o')
   assert u+w>=1 and u+2*w<=7
   assert (2*u>8)==(len(set(a))==len(set(l))==1)
   table[state(a,l)]=[v,u,w]
 extreme=list(extremes())
 expected=json.loads((P(__file__).parent/'compressed-01.json').read_bytes())
 count=3*sum(v[3]==3 for v in extreme)
 assert count==expected['equal']['73']==24 and '72'not in expected['equal']
 print(json.dumps(dict(groups=classify(),signs=table,extremal=extreme,equal73=count),sort_keys=True))
if __name__=='__main__':main()

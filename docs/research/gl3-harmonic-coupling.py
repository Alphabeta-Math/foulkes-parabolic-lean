from fractions import Fraction as F
from math import factorial
from collections import defaultdict
import json
ZERO=(0,)*6

def add(P,Q,c=1):
 R=defaultdict(F,P)
 for m,a in Q.items():R[m]+=c*a
 return {m:a for m,a in R.items()if a}
def mul(P,Q):
 R=defaultdict(F)
 for m,a in P.items():
  for n,b in Q.items():R[tuple(x+y for x,y in zip(m,n))]+=a*b
 return dict(R)
def diff(P,i,j,sgn=1):
 R=defaultdict(F)
 for m,a in P.items():
  if not m[i] or not m[j]:continue
  n=list(m);c=n[i];n[i]-=1;c*=n[j];n[j]-=1;R[tuple(n)]+=sgn*c*a
 return dict(R)
def Delta(P):return add(add(diff(P,0,5),diff(P,1,4),-1),diff(P,2,3))
def mon(i,j):
 u=[0]*6;u[i]+=1;u[j]+=1;return {tuple(u):F(1)}
r=add(add(mon(0,5),mon(1,4),-1),mon(2,3))
def project(P,p,q):
 out={};Dj=P;rp={ZERO:F(1)}
 for j in range(min(p,q)+1):
  c=F((-1)**j*factorial(p+q+1-j),factorial(j)*factorial(p+q+1));out=add(out,mul(rp,Dj),c);Dj=Delta(Dj);rp=mul(rp,r)
 return out

def F01(P):
 out=defaultdict(F)
 for m,a in P.items():
  for donor,receiver in [(0,1),(4,5)]:
   if m[donor]:
    n=list(m);n[donor]-=1;n[receiver]+=1;out[tuple(n)]+=a*m[donor]
 return dict(out)
def inner(P,Q):
 return sum(a*Q.get(m,0)*__import__('functools').reduce(lambda x,y:x*y,(factorial(t)for t in m),1)for m,a in P.items())
def case(g,B,C,D):
 g0,g1,d=g;A=sum(g)-B-C;h=A-D;s=C-d;p=g0-g1;q=g1-d
 assert g0>=B>=g1>=C>=d and g0>=D>=g1 and h>=0
 m0=(g0-B,B-g1,0,g1-C,0,s);m1=(D-g1,g0-D,0,g1-C,s,0);P0=project({m0:F(1)},p,q);P1=project({m1:F(1)},p,q)
 assert not Delta(P0) and not Delta(P1)
 V=P0
 for _ in range(h):V=F01(V)
 actual=inner(P1,V);expected=F(factorial(g0-B)*factorial(g0-C+1)*factorial(g0-D)*factorial(g1-C)*factorial(s),factorial(g0-d+1))
 assert actual==expected and actual>0
 raw={m0:F(1)}
 for _ in range(h):raw=F01(raw)
 raw=project(raw,p,q);coef=F(factorial(g0-B)*factorial(g0-C+1),factorial(D-g1)*factorial(g0-d+1));assert raw.get(m1,0)==coef
 return {'gamma':g,'B':B,'C':C,'D':D,'h':h,'projector_index':s,'coefficient':str(coef),'pairing':str(actual)}
if __name__=='__main__':
 cases=[((4,2,0),3,1,2),((7,2,1),2,2,3),((5,3,1),3,1,3),((6,3,0),3,3,3),((8,4,1),4,3,4),((2,2,2),2,2,2)]
 print(json.dumps({'scope':'Exact polynomial replay of the proved uniform harmonic-coupling identity; tests do not replace the symbolic proof.','all_passed':True,'cases':[case(*args)for args in cases]},indent=2))

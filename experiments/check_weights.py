from itertools import combinations_with_replacement,permutations
from collections import Counter
import json

def add(x,y,shift=0,scale=1):
 z=list(x)+[0]*max(0,len(y)+shift-len(x))
 for i,v in enumerate(y):z[i+shift]+=scale*v
 return z

def mul(x,y):
 if not x or not y:return []
 z=[0]*(len(x)+len(y)-1)
 for i,u in enumerate(x):
  for j,v in enumerate(y):z[i+j]+=u*v
 return z

def gauss(n,k):
 if k<0 or k>n:return []
 rows={(0,0):[1]}
 for t in range(1,n+1):
  for j in range(t+1):
   if j==0 or j==t:rows[t,j]=[1]
   else:rows[t,j]=add(rows[t-1,j],rows[t-1,j-1],shift=t-j)
 return rows[n,k]

def coeff(poly,i):return poly[i] if 0<=i<len(poly) else 0

def weights(a,b):
 types=[(j,k) for k in range(a+1) for j in range(a-k+1)]
 c=Counter()
 for terms in combinations_with_replacement(types,b):c[sum(t[0] for t in terms),sum(t[1] for t in terms)]+=1
 return c

def wt_multiplicity(c,r):
 pieces=[]
 for sig in permutations(range(3)):
  inv=sum(sig[i]>sig[j] for i in range(3) for j in range(i+1,3))
  j=r+sig[1]-1;k=2+sig[2]-2
  val=c[j,k] if j>=0 and k>=0 else 0
  pieces.append({'permutation':sig,'sign':(-1)**inv,'count':val})
 return sum(x['sign']*x['count'] for x in pieces),pieces

def main():
    checks=[]
    for a in range(2,6):
     for b in range(2,6):
      c=weights(a,b);p=mul(gauss(b-1,2),gauss(a+b-2,b))
      for r in range(2,(a*b-2)//2+1):
       actual,pieces=wt_multiplicity(c,r)
       predicted=coeff(p,r-2)-coeff(p,r-3)
       assert actual==predicted,(a,b,r,actual,predicted)
       checks.append({'a':a,'b':b,'r':r,'multiplicity':actual})
    counterexamples=[]
    for a,b,r in [(4,4,3),(2,4,3)]:
     c=weights(a,b);actual,pieces=wt_multiplicity(c,r)
     delta=add([1]*a,[1]*(2*a-1),scale=0)
     delta=[0]*(2*a-1)
     for j in range(a):delta[j]+=1;delta[2*j]-=1
     err=mul(delta,gauss(a+b-2,b-2))
     printed=actual+coeff(err,r)-coeff(err,r-1)
     counterexamples.append({'counterexample':{'a':a,'b':b,'r':r,'lambda':[a*b-r-2,r,2]},'actual':actual,'printed_source_formula':printed,'weyl_terms':pieces})
    print(json.dumps({'scope':'Direct vector-partition weights versus corrected formula; finite checks only.','checks':checks,'count':len(checks),'counterexamples':counterexamples},indent=2))

if __name__=='__main__':main()

from collections import defaultdict
from math import comb
import json
# Elements of Sym(Sym^a C^k), using outer variables f_j=x1^(a-j)x2^j.
def add(*ps):
 r=defaultdict(int)
 for p in ps:
  for e,c in p.items():r[e]+=c
 return {e:c for e,c in r.items() if c}
def scale(p,c):return {e:c*v for e,v in p.items() if c*v}
def mul(p,q):
 r=defaultdict(int)
 for e,c in p.items():
  for f,d in q.items():r[tuple(x+y for x,y in zip(e,f))]+=c*d
 return {e:c for e,c in r.items() if c}
def E(p):
 r=defaultdict(int)
 for e,c in p.items():
  for j in range(1,len(e)):
   if e[j]:
    ee=list(e);ee[j]-=1;ee[j-1]+=1
    r[tuple(ee)]+=c*e[j]*j
 return {e:c for e,c in r.items() if c}
def mon(*js):
 e=[0]*5
 for j in js:e[j]+=1
 return {tuple(e):1}
q=add(mon(0,2),scale(mon(1,1),-1))
v=mul(mon(0,0),q)
v1=mul(mon(0,0),add(mon(0,4),scale(mon(1,3),-4),scale(mon(2,2),3)))
v2=mul(q,q)
assert E(v)=={} and E(v1)=={} and E(v2)=={}
assert v1[(3,0,0,0,1)]==1 and (3,0,0,0,1) not in v2
out={'raw_monomial_obstruction':{'a':4,'b':4,'weight':[14,2],'highest_vector':'f0^2(f0 f2-f1^2)','E_result':E(v)},'multiplicity_free_obstruction':{'a':4,'b':4,'weight':[12,4],'vector1':'f0^2(f0 f4-4 f1 f3+3 f2^2)','vector2':'(f0 f2-f1^2)^2','E_results':[E(v1),E(v2)],'independence':'coefficient of f0^3 f4 is 1 in vector1, 0 in vector2; vector2 has f1^4 coefficient 1'},'Chow_quotient_dimension_obstruction':{'a':4,'b':5,'k':3,'domain':comb(15+5-1,5),'codomain':comb(21+4-1,4)}}
assert out['Chow_quotient_dimension_obstruction']['domain']==11628
assert out['Chow_quotient_dimension_obstruction']['codomain']==10626
open('/tmp/foulkes-invariant-obstructions-output.json','w').write(json.dumps(out,indent=2)+'\n')
print(json.dumps(out))

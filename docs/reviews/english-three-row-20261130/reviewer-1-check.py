from functools import lru_cache
from collections import defaultdict
from itertools import product
import json
@lru_cache(None)
def gb(u,v):
 if v<0 or v>u:return ()
 if v==0 or v==u:return (1,)
 x,y=gb(u-1,v),gb(u-1,v-1); z=[0]*(v*(u-v)+1)
 for i,a in enumerate(x):z[i]+=a
 for i,a in enumerate(y):z[i+u-v]+=a
 return tuple(z)
def mul(x,y):
 z=[0]*(len(x)+len(y)-1)
 for i,a in enumerate(x):
  for j,b in enumerate(y):z[i+j]+=a*b
 return z
def weights(a,b):
 dp={(0,0,0):1}
 for k in range(3):
  for j in range(a-k+1):
   new=dict(dp)
   for (n,s,c),v in dp.items():
    for m in range(1,b-n+1):
     if c+m*k>2:break
     key=(n+m,s+m*j,c+m*k)
     new[key]=new.get(key,0)+v
   dp=new
 return [[dp.get((b,s,c),0) for s in range(a*b+1)] for c in range(3)]
def co(p,i):return p[i] if 0<=i<len(p) else 0
@lru_cache(None)
def parts(n,m=None):
 if n==0:return ((),)
 if m is None:m=n
 return tuple((i,)+p for i in range(min(n,m),0,-1) for p in parts(n-i,i))
@lru_cache(None)
def trees(n,k):
 if k==1:return {(n,):1}
 out=defaultdict(int)
 for p in parts(k):
  kids=[]
  for j in sorted(set(p)):
   c=(n+2)*j-2*sum(min(x,j) for x in p)
   if c<0:break
   kids.append(trees(c,p.count(j)))
  else:
   for opts in product(*[list(d.items()) for d in kids]):
    leaves=tuple(x for leaf,_ in opts for x in leaf)
    m=1
    for _,v in opts:m*=v
    out[leaves]+=m
 return dict(out)
def marks(ds,k):
 if k<0 or 2*k>sum(ds):return 0
 dp={0:1}; pref=ds[0]
 for d in ds[1:]:
  nd=defaultdict(int)
  for cur,m in dp.items():
   for inc in range(min(pref-2*cur,d)+1):nd[cur+inc]+=m
  dp=nd;pref+=d
 return dp.get(k,0)
res={'weight_and_product':[],'tree_and_mark':[],'a4_pairs':[]}
for a in range(4,10):
 for b in range(4,10):
  ws=weights(a,b); prod=mul(gb(b-1,2),gb(a+b-2,b))
  formulas=[gb(a+b,b),mul([1]*a,gb(a+b-1,b-1))]
  f2a=mul([1]*(a-1),gb(a+b-1,b-1));f2b=mul(gb(a+1,2),gb(a+b-2,b-2))
  formulas.append([co(f2a,i)+co(f2b,i) for i in range(a*b+1)])
  assert all(all(co(ws[c],s)==co(formulas[c],s) for s in range(a*b+1)) for c in range(3))
  for r in range(2,(a*b-2)//2+1):
   w=co(ws[2],r)-co(ws[2],r-1)-co(ws[1],r+1)+co(ws[1],r-1)+co(ws[0],r+1)-co(ws[0],r)
   assert w==co(prod,r-2)-co(prod,r-3),(a,b,r,w)
  res['weight_and_product'].append([a,b])
  if a<=6 and b<=6:
   ts1,ts2=trees(b-3,2),trees(a-2,b)
   vals=[]
   for r in range(2,(a*b-2)//2+1):
    v=0
    for l,m in ts1.items():
     for ll,mm in ts2.items():
      ds=l+ll;dd=a*b-6-sum(ds)
      assert dd>=0 and dd%2==0
      v+=m*mm*marks(ds,r-2-dd//2)
    assert v==co(prod,r-2)-co(prod,r-3),(a,b,r,v)
    vals.append(v)
   res['tree_and_mark'].append({'a':a,'b':b,'values':vals,'tree_pair_number':sum(ts1.values())*sum(ts2.values())})
for b in range(4,41):
 prod=mul(gb(b-1,2),gb(b+2,2))
 for r in range(2,2*b):
  n=sum(0<=r-2-2*j-2*k<=min(2*b-6-4*j,2*b-4*k) for j in range((b-3)//2+1) for k in range(b//2+1))
  assert n==co(prod,r-2)-co(prod,r-3),(b,r,n)
 res['a4_pairs'].append(b)
ws=weights(4,4)
res['example']={'six_terms':[ws[2][3],ws[2][2],ws[1][4],ws[1][2],ws[0][4],ws[0][3]]}
# Printed Prop 4.5 replaces repeated-pair q^{2j} by q^j.
err=mul([1,1,1,1],gb(6,4))
true_repeat=mul([1,0,1,0,1,0,1],gb(6,4))
res['example']['printed_multiplicity']=1+(co(err,3)-co(err,2))-(co(true_repeat,3)-co(true_repeat,2))
open('/tmp/foulkes-review1-computation.json','w').write(json.dumps(res,indent=2)+'\n')
print(json.dumps({'checks':{k:len(v) for k,v in res.items() if isinstance(v,list)},'example':res['example']}))

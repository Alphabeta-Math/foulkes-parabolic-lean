from itertools import combinations,permutations
from math import factorial
from fractions import Fraction
from importlib.machinery import SourceFileLoader
import json
m=SourceFileLoader('r','/tmp/foulkes-q-universal-rows.py').load_module()
mc=SourceFileLoader('gc','/tmp/foulkes-global-cancellation-round2.py').load_module()

def d0(k,roots,S):
 out={};ls=sorted(S)
 for pos,(i,l) in enumerate(ls):
  for j in range(i+1,l):
   seq=ls[:pos]+[(i,j),(j,l)]+ls[pos+1:]
   if len(set(seq))<len(seq):continue
   inv=sum(seq[u]>seq[v] for u in range(len(seq)) for v in range(u+1,len(seq)))
   T=frozenset(seq);out[T]=out.get(T,0)+(-1)**(pos+1+inv)
 return {T:c for T,c in out.items() if c}

def symcase(k,lam,parity=None,return_data=False,complement_only=True,bound="d0"):
 roots=list(combinations(range(k),2));sets=[frozenset(R for j,R in enumerate(roots) if mask>>j&1) for mask in range(1<<len(roots))]
 harmonic={frozenset(R for R in roots if p[R[0]]>p[R[1]]) for p in permutations(range(k))}
 delta={S:m.score(S,k) for S in sets};d0rows={S:d0(k,roots,S) for S in sets};D0adj={S:{} for S in sets}
 for S,targets in d0rows.items():
  for T,c in targets.items():D0adj[T][S]=c
 B=[];norm=[]
 for S in sets:
  if complement_only and S in harmonic:continue
  u=tuple(lam[i]+delta[S][i] for i in range(k))
  if min(u)<0:continue
  B.append((S,u));norm.append(__import__('functools').reduce(lambda a,b:a*b,(factorial(t) for t in u),1))
 idx={b:i for i,b in enumerate(B)};n=len(B);C=[[0]*n for _ in B];D0=[[0]*n for _ in B]
 for col,(S,u) in enumerate(B):
  for T,c in list(d0rows[S].items())+list(D0adj[S].items()):
   row=idx.get((T,u))
   if row is not None:C[row][col]+=c;D0[row][col]+=c
  for ri,(i,j) in enumerate(roots):
   T=S.symmetric_difference([(i,j)]);sign=(-1)**sum(R in S for R in roots[:ri]);v=list(u)
   if (i,j) in S:
    if not u[i]:continue
    coef=u[i];v[i]-=1;v[j]+=1
   else:
    if not u[j]:continue
    coef=u[j];v[i]+=1;v[j]-=1
   row=idx.get((T,tuple(v)))
   if row is not None:C[row][col]+=sign*coef
 assert all(norm[i]*C[i][j]==norm[j]*C[j][i] for i in range(n) for j in range(n))
 A=[[sum(norm[r]*(C[r][i]*C[r][j]-(D0[r][i]*D0[r][j] if bound=="d0" else int(r==i and r==j))) for r in range(n)) for j in range(n)] for i in range(n)]
 if return_data:return B,norm,C,D0,A
 if parity is not None:
  inds=[i for i,(S,u) in enumerate(B) if len(S)%2==parity];B=[B[i] for i in inds];A=[[A[i][j] for j in inds] for i in inds];n=len(B)
 # Exact LDL congruence, retaining coordinate vectors to return an actual witness.
 M=[list(map(Fraction,row)) for row in A];basis=[[Fraction(int(i==j)) for i in range(n)] for j in range(n)]
 for p in range(n):
  if M[p][p]<0:
   assert sum(basis[p][i]*A[i][j]*basis[p][j] for i in range(n) for j in range(n))==M[p][p]
   return {'lambda':lam,'complement_dimension':n,'bound_failed':True,'quadratic_value':str(M[p][p]),'witness':[{'root_subset':sorted(B[i][0]),'coefficient_weight':B[i][1],'coefficient':str(x)} for i,x in enumerate(basis[p]) if x]}
  if not M[p][p]:
   q=next((j for j in range(p+1,n) if M[p][j]),None)
   if q is None:continue
   # v=e_p+t e_q, choose rational small t with negative 2t M_pq+t² M_qq.
   t=-Fraction(1 if M[p][q]>0 else -1,1+abs(M[q][q])+abs(M[p][q]));vec=[a+t*b for a,b in zip(basis[p],basis[q])];val=sum(vec[i]*A[i][j]*vec[j] for i in range(n) for j in range(n));assert val<0
   return {'lambda':lam,'complement_dimension':n,'bound_failed':True,'quadratic_value':str(val),'witness':[{'root_subset':sorted(B[i][0]),'coefficient_weight':B[i][1],'coefficient':str(x)} for i,x in enumerate(vec) if x]}
  for j in range(p+1,n):
   t=M[p][j]/M[p][p]
   if not t:continue
   basis[j]=[a-t*b for a,b in zip(basis[j],basis[p])]
  for i in range(p+1,n):
   for j in range(i,n):M[i][j]-=M[p][i]*M[p][j]/M[p][p];M[j][i]=M[i][j]
 return {'lambda':lam,'complement_dimension':n,'bound_failed':False}
if __name__=='__main__':
 r=[]
 for N in range(1,13):
  for lam in mc.parts(N,4):
   t=symcase(4,lam);r.append(t)
   if t['bound_failed']:
    print(json.dumps(t,indent=2));json.dump(r,open('/tmp/foulkes-q-complement-bound-results.json','w'),indent=2);raise SystemExit
 print('no failure');json.dump(r,open('/tmp/foulkes-q-complement-bound-results.json','w'),indent=2)

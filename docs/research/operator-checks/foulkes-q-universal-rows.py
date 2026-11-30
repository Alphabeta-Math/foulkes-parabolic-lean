from itertools import combinations,permutations
from fractions import Fraction
from collections import defaultdict
import json

def score(S,k):
 d=list(range(k))
 for i,j in S:d[i]+=1;d[j]-=1
 return tuple(d[i]-i for i in range(k))

def pbw_product(A,B,k):
 # A is None (identity) or matrix-unit index; B is matrix-unit index.
 if A is None:return {(B,):1}
 if A<=B:return {(A,B):1}
 a,b=divmod(A,k);c,d=divmod(B,k);out={(B,A):1}
 if b==c:out[(a*k+d,)]=out.get((a*k+d,),0)+1
 if a==d:out[(c*k+b,)]=out.get((c*k+b,),0)-1
 return {w:v for w,v in out.items() if v}

def solve(columns,target):
 # Solve over Q; equations indexed by (source column, PBW monomial).
 keys=set(target)
 for c in columns:keys.update(c)
 eqs=[]
 for key in keys:
  row={i:Fraction(c[key]) for i,c in enumerate(columns) if c.get(key)}
  rhs=Fraction(target.get(key,0))
  if row or rhs:eqs.append((row,rhs))
 piv={}
 for row,rhs in eqs:
  while row:
   p=min(row)
   if p not in piv:
    t=row[p];row={i:v/t for i,v in row.items()};rhs/=t;piv[p]=(row,rhs);break
   rr,bb=piv[p];t=row[p]
   for i,v in rr.items():
    z=row.get(i,0)-t*v
    if z:row[i]=z
    else:row.pop(i,None)
   rhs-=t*bb
  else:
   if rhs:return None
 x=[Fraction(0)]*len(columns)
 for p,(row,rhs) in sorted(piv.items(),reverse=True):x[p]=rhs-sum(v*x[i] for i,v in row.items() if i!=p)
 # independently verify reconstructed target
 got=defaultdict(Fraction)
 for c,t in zip(columns,x):
  for key,v in c.items():got[key]+=t*v
 assert all(got[key]==target.get(key,0) for key in set(got)|set(target))
 return x

def test(k):
 roots=list(combinations(range(k),2));sets=[frozenset(R for j,R in enumerate(roots) if mask>>j&1) for mask in range(1<<len(roots))]
 harmonic={frozenset(R for R in roots if p[R[0]]>p[R[1]]):p for p in permutations(range(k))}
 odd=sorted((S for S in harmonic if len(S)%2),key=lambda S:harmonic[S]);even=sorted((S for S in harmonic if not len(S)%2),key=lambda S:harmonic[S])
 rows={S:{} for S in sets if not len(S)%2}
 for col,S in enumerate(odd):
  for ri,R in enumerate(roots):
   T=S.symmetric_difference([R]);a,b=R
   sign=(-1)**sum(P in S for P in roots[:ri]);op=(b*k+a) if R in S else (a*k+b)
   rows[T][col]=(op,sign)
 cases=[]
 for T in rows:
  if T in harmonic or not rows[T]:continue
  deltaT=score(T,k);unknowns=[];columns=[]
  for r,S in enumerate(even):
   d=tuple(a-b for a,b in zip(deltaT,score(S,k)))
   ops=[]
   if not any(d):ops=[None]+[i*k+i for i in range(k)]
   else:
    plus=[i for i,x in enumerate(d) if x==1];minus=[i for i,x in enumerate(d) if x==-1]
    if len(plus)==len(minus)==1 and sum(abs(x) for x in d)==2:ops=[plus[0]*k+minus[0]]
   for A in ops:
    c=defaultdict(int)
    for col,(B,sign) in rows[S].items():
     for w,coef in pbw_product(A,B,k).items():c[col,w]+=sign*coef
    columns.append(dict(c));unknowns.append((r,A))
  target={(col,(B,)):sign for col,(B,sign) in rows[T].items()};x=solve(columns,target)
  case={'root_subset':sorted(T),'score_shift':deltaT,'unknown_count':len(unknowns),'solved_degree1':x is not None}
  if x is not None:case['factorization']=[{'harmonic_even_permutation':harmonic[even[r]],'left_matrix_unit':None if A is None else divmod(A,k),'coefficient':str(c)} for (r,A),c in zip(unknowns,x) if c]
  else:case['row_entries']=[{'odd_permutation':harmonic[odd[col]],'matrix_unit':divmod(B,k),'coefficient':sign} for col,(B,sign) in rows[T].items()]
  cases.append(case)
 return {'k':k,'harmonic_odd_columns':len(odd),'harmonic_even_rows':len(even),'discarded_rows_with_action_support':len(cases),'degree1_solved':sum(c['solved_degree1'] for c in cases),'cases':cases}
if __name__=='__main__':
 report={'statement':'Universal U(glk) row-factorization diagnostic; PBW degree<=1 left coefficients. Every reported solution is verified by exact PBW coefficient reconstruction.','tests':[]}
 for k in [3,4,5]:
  t=test(k);report['tests'].append(t);print(k,t['degree1_solved'],'/',t['discarded_rows_with_action_support'],flush=True)
  with open('/tmp/foulkes-q-universal-rows-results.json','w') as f:json.dump(report,f,indent=2)

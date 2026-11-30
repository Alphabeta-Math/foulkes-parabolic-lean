from itertools import combinations_with_replacement, permutations
from collections import defaultdict,deque,Counter
import json,time

def comps(n,k):
 if k==1: yield(n,);return
 for x in range(n+1):
  for y in comps(n-x,k-1):yield(x,)+y

def parts(n,k,m=None):
 if k==0:
  if n==0:yield()
  return
 for x in range(min(n,m or n),-1,-1):
  if n-x>(k-1)*x:continue
  for y in parts(n-x,k-1,x):yield(x,)+y

def parity(p):return sum(p[i]>p[j] for i in range(len(p)) for j in range(i+1,len(p)))%2

def match(adj,nright,statistics=None):
 pairu=[-1]*len(adj);pairv=[-1]*nright
 while True:
  dist=[-1]*len(adj);q=deque()
  for u in range(len(adj)):
   if pairu[u]<0:dist[u]=0;q.append(u)
  found=False
  while q:
   u=q.popleft()
   for v in adj[u]:
    u2=pairv[v]
    if u2<0:found=True
    elif dist[u2]<0:dist[u2]=dist[u]+1;q.append(u2)
  if not found:break
  def dfs(u):
   for v in adj[u]:
    u2=pairv[v]
    if u2<0 or (dist[u2]==dist[u]+1 and dfs(u2)):
     if statistics is not None and u2<0:statistics[2*dist[u]+1]=statistics.get(2*dist[u]+1,0)+1
     pairu[u]=v;pairv[v]=u;return True
   dist[u]=-1;return False
  for u in range(len(adj)):
   if pairu[u]<0:dfs(u)
 return pairu,pairv

def test(a,b,k,only_adjacent=False,bruhat_cover=False,unit_only=False,lambda_list=None):
 types=list(comps(a,k));bywt=defaultdict(list)
 perms=list(permutations(range(k)));sgn={p:parity(p) for p in perms}
 targets=None if lambda_list is None else {tuple(lam[i]+p[i]-i for i in range(k)) for lam in lambda_list for p in perms if all(lam[i]+p[i]-i>=0 for i in range(k))}
 for M in combinations_with_replacement(types,b):
  wt=tuple(map(sum,zip(*M)))
  if targets is None or wt in targets:bywt[wt].append(M)
 cases=[]
 for lam in (parts(a*b,k) if lambda_list is None else lambda_list):
  objs=[[],[]]
  for p in perms:
   alpha=tuple(lam[i]+p[i]-i for i in range(k))
   if min(alpha)<0:continue
   objs[sgn[p]].extend((p,M) for M in bywt[alpha])
  pidx={obj:i for i,obj in enumerate(objs[0])};adj=[]
  for p,M in objs[1]:
   nbr=set()
   for i in range(k):
    for j in range(i+1,k):
     if only_adjacent and j!=i+1:continue
     delta=p[j]-p[i]
     if unit_only and abs(delta)!=1:continue
     q=list(p);q[i],q[j]=q[j],q[i];q=tuple(q)
     if bruhat_cover and abs(sum(p[u]>p[v] for u in range(k) for v in range(u+1,k))-sum(q[u]>q[v] for u in range(k) for v in range(u+1,k)))!=1:continue
     for c in set(M):
      d=list(c);d[i]+=delta;d[j]-=delta
      if min(d)<0:continue
      N=list(M);N.remove(c);N.append(tuple(d));N=tuple(sorted(N))
      v=pidx.get((q,N))
      if v is not None:nbr.add(v)
   adj.append(sorted(nbr))
  greedy_used=set()
  for ns in adj:
   for v in ns:
    if v not in greedy_used:greedy_used.add(v);break
  augment_stats={}
  pu,pv=match(adj,len(objs[0]),augment_stats);unmatched=[i for i,v in enumerate(pu) if v<0]
  assert len({v for v in pu if v>=0})==sum(v>=0 for v in pu)
  assert all(v<0 or v in adj[u] for u,v in enumerate(pu))
  case={'lambda':lam,'negative':len(objs[1]),'positive':len(objs[0]),'matching':len(objs[1])-len(unmatched),'isolated':sum(not x for x in adj),'lex_greedy_matching':len(greedy_used),'augmenting_path_length_histogram':augment_stats}
  if unmatched:
   # Alternating BFS from unmatched negatives produces a Hall witness S,N(S).
   S=set(unmatched);N=set();Q=deque(unmatched)
   while Q:
    u=Q.popleft()
    for v in adj[u]:
     if v not in N:
      N.add(v)
      if pv[v]>=0 and pv[v] not in S:S.add(pv[v]);Q.append(pv[v])
   assert len(S)>len(N) and {v for u in S for v in adj[u]}==N
   case['hall']={'left_size':len(S),'neighbor_size':len(N),'left_objects':[objs[1][u] for u in sorted(S)],'neighbor_objects':[objs[0][v] for v in sorted(N)]}
  cases.append(case)
 return {'a':a,'b':b,'rows':k,'only_adjacent_row_transpositions':only_adjacent,'bruhat_cover_only':bruhat_cover,'unit_transfer_only':unit_only,'targeted_partition_list':lambda_list,'cases':cases,'failure_count':sum('hall'in c for c in cases)}
if __name__=='__main__':
 cases=json.load(open('/tmp/foulkes-global-cancellation-round2-cases.json'))
 report={'status':'Finite local-move graph tests; no general positive rule proved.','move':'Transpose two entries of determinant permutation p; change one column by corresponding transfer p[j]-p[i] between rows i,j; then forget column order.','tests':[]}
 for a,b,k,adj,cover,unit in cases:
  t=test(a,b,k,adj,cover,unit);report['tests'].append(t)
  print('case',a,b,k,'adjacent',adj,'cover',cover,'unit',unit,'failures',t['failure_count'],flush=True)
  with open('/tmp/foulkes-global-cancellation-round2-computation.json','w') as f:json.dump(report,f,indent=2)

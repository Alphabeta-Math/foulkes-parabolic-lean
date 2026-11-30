from collections import defaultdict
import json

def T(poly,i):
 out=defaultdict(int)
 for u,c in poly.items():
  if not u[i+1]:continue
  v=list(u);v[i]+=1;v[i+1]-=1;v[i],v[i+1]=v[i+1],v[i]
  out[tuple(v)]+=c*u[i+1]
 return dict(out)

def compose(poly,ops):
 for i in reversed(ops):poly=T(poly,i)
 return poly
v={(0,2,4):1};left=compose(v,[0,1,0]);right=compose(v,[1,0,1]);defect={u:left.get(u,0)-right.get(u,0)for u in set(left)|set(right)}
assert left=={(2,2,2):24} and right=={(2,2,2):36} and defect=={(2,2,2):-12}
print(json.dumps({'module':'Sym^6(C3)','dominant_lambda':[2,2,2],'source_dot_weight_w0':[0,2,4],'source_monomial':'x2^2*x3^4','left_T1T2T1':left.popitem(),'right_T2T1T2':right.popitem(),'difference':defect.popitem(),'operator_identity':'T1T2T1-T2T1T2=-S_w0 E13^2'},indent=2))

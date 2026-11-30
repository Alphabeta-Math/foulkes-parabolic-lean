import sympy as s,json
T=s.symbols('T')
cases=[(7,4,1),(8,5,2),(9,4,2),(10,6,1),(11,4,1),(9,6,2),(12,7,3),(13,6,1),(14,7,4),(15,8,2)]
rows=[]
for vals in cases:
 b=list(map(s.Rational,vals));a=s.Integer(1)
 nodes=[2*x-1 for x in b]+[b[i]+b[j] for i in range(3) for j in range(i+1,3)]
 if len(set(nodes))<6:continue
 D=s.prod(b)*s.prod(T-x for x in nodes)
 terms=[]
 for i in range(3):
  c=(b[i]-a)*(b[i]-a-1)/s.prod((b[i]-b[j])*(b[i]-b[j]-1) for j in range(3) if j!=i)
  terms.append(c*2*(b[i]-1)/(b[i]*(T-2*b[i]+1)))
 for i in range(3):
  for j in range(i+1,3):
   k=3-i-j
   c=-2*(b[i]-a)*(b[j]-a)/(((b[i]-b[j])**2-1)*(b[i]-b[k])*(b[j]-b[k]))
   terms.append(c*(b[i]+b[j]-1)**2/(2*b[i]*b[j]*(T-b[i]-b[j])))
 N=sum(s.cancel(D*term) for term in terms)
 e1=sum(b);e2=sum(b[i]*b[j] for i in range(3) for j in range(i+1,3));e3=s.prod(b)
 Q=s.Poly(s.cancel(e3*(3*T-2*e1+1)-N/(T-1)**2),T)
 rows.append({'beta':list(vals),'e':[e1,e2,e3],'coeffs':Q.all_coeffs()})
print(rows,flush=True)
for deg,basis in [(2,lambda a,b,c:[a,1]),(1,lambda a,b,c:[a*a,b,a,1]),(0,lambda a,b,c:[a**3,a*b,c,a*a,b,a,1])]:
 M=s.Matrix([basis(*r['e']) for r in rows]);v=s.Matrix([r['coeffs'][3-deg] for r in rows]);print(deg,s.linsolve((M,v)),flush=True)
json.dump(rows,open('/tmp/foulkes-fused-cubic-interpolation.json','w'),default=str,indent=2)

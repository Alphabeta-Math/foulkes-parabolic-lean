import sympy as s,json
x,y,z,a,T=s.symbols('x y z a T');B=[x,y,z]
e1=x+y+z;e2=x*y+x*z+y*z;e3=x*y*z
Q=T**3+(2-3*e1)*T**2+(2*e1**2+4*e2-4*e1+1)*T-4*e1*e2+4*e3+2*e1**2-e1
N=(T-1)*(a*(a-T)*Q+e3*(T-1)*(3*T-2*e1+1))
nodes=[2*b-1 for b in B]+[x+y,x+z,y+z]
checks=[]
for node,kind in [(2*x-1,'same'),(x+y,'distinct')]:
 rhs=N.subs(T,node)/(e3*s.prod(node-r for r in nodes if r!=node))
 if kind=='same':lhs=(x-a)*(x-a-1)/((x-y)*(x-y-1)*(x-z)*(x-z-1))*2*(x-1)/x
 else:lhs=-2*(x-a)*(y-a)/(((x-y)**2-1)*(x-z)*(y-z))*(x+y-1)**2/(2*x*y)
 res=s.factor(s.cancel(lhs-rhs));print(kind,res,flush=True);checks.append({'type':kind,'difference':str(res)})
json.dump({'checks':checks,'numerator':str(N),'cubic':str(Q),'argument':'Symmetry covers all six residues; both functions vanish at infinity.'},open('/tmp/foulkes-fused-residue-check.json','w'),indent=2)

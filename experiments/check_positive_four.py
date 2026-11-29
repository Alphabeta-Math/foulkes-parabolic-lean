import json
from check_weights import gauss,mul,coeff
rows=[]
for b in range(4,41):
 p=mul(gauss(b-1,2),gauss(b+2,2))
 for r in range(2,2*b):
  t=r-2
  pairs=[(j,k) for j in range((b-3)//2+1) for k in range(b//2+1) if 0<=t-2*j-2*k<=min(2*b-6-4*j,2*b-4*k)]
  m=coeff(p,t)-coeff(p,t-1)
  assert m==len(pairs),(b,r,m,pairs)
  rows.append({'b':b,'r':r,'multiplicity':m})
print(json.dumps({'scope':'Positive two-integer rule for a=4 versus corrected Gaussian coefficient; finite checks only.','checks':len(rows),'all_passed':True,'examples':[x for x in rows if x['b']==4]},indent=2))

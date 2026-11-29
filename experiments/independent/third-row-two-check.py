"""Exact independent weight enumeration and polynomial identities; stdlib only."""
import itertools, json, math
from collections import Counter
from functools import cache

def add(*ps):
    d=Counter()
    for p in ps:
        for k,v in p.items(): d[k]+=v
    return {k:v for k,v in d.items() if v}
def scale(p,c): return {k:c*v for k,v in p.items() if c*v}
def shift(p,s): return {k+s:v for k,v in p.items()}
def mul(p,q):
    d=Counter()
    for i,a in p.items():
        for j,b in q.items(): d[i+j]+=a*b
    return {k:v for k,v in d.items() if v}
@cache
def gaussian(n,k):
    if k<0 or k>n:return {}
    if k==0 or k==n:return {0:1}
    return add(gaussian(n-1,k),shift(gaussian(n-1,k-1),n-k))
def qint(a):return {i:1 for i in range(a)}
def P(b,a):return gaussian(a+b,b)
def formulas(a,b):
    p,p1,p2=P(b,a),P(b-1,a),P(b-2,a)
    m1=mul(qint(a),p1)
    m2=add(mul(qint(a-1),p1),mul(gaussian(a+1,2),p2))
    G=add(m2,scale(m1,-1),scale(shift(m1,-1),-1),shift(p,-1))
    factored=shift(mul(gaussian(b-1,2),gaussian(a+b-2,b)),2)
    assert G==factored,(a,b,G,factored)
    correct=add(G,scale(shift(G,1),-1))
    # Prop4.8 p12: expression whose coefficient at q^(r+1) is asserted.
    # Its first factor equals (q-q^2)([a]_q+q*Gaussian(a,2)).
    wrong_m2_base=add(qint(a),shift(gaussian(a,2),1))
    printed=add(mul({1:1,2:-1},mul(wrong_m2_base,p2)),
                mul({a+1:1,0:-1},p1),mul({0:1,1:-1},p))
    return G,correct,printed

def brute_weights(a,b):
    monomials=[(a-y-z,y,z) for z in range(a+1) for y in range(a-z+1)]
    weights=Counter()
    for chosen in itertools.combinations_with_replacement(monomials,b):
        weights[tuple(map(sum,zip(*chosen)))]+=1
    assert sum(weights.values())==math.comb(len(monomials)+b-1,b)
    return weights
def jt(weights,L,r):
    terms=[((L,r,2),1),((L,r+1,1),-1),((L+1,r-1,2),-1),
           ((L+1,r+1,0),1),((L+2,r-1,1),1),((L+2,r,0),-1)]
    return sum(sign*weights[w] for w,sign in terms),[
        dict(weight=w,sign=sign,weight_multiplicity=weights[w]) for w,sign in terms]

out={'factorization_cases':0,'weight_checks':[],'printed_formula_counterexamples':[]}
for a,b in itertools.product(range(2,13),repeat=2):
    formulas(a,b);out['factorization_cases']+=1
for a,b in [(2,4),(3,3),(3,4),(4,3),(4,4),(4,5),(5,4)]:
    weights=brute_weights(a,b);G,correct,printed=formulas(a,b)
    for r in range(2,(a*b-2)//2+1):
        L=a*b-r-2
        direct,terms=jt(weights,L,r)
        assert direct==correct.get(r,0),(a,b,r,direct,correct.get(r,0))
        row=dict(a=a,b=b,partition=[L,r,2],direct_jacobi_trudi=direct,
                 factored_formula=correct.get(r,0),printed_DIK_4_8=printed.get(r+1,0),terms=terms)
        out['weight_checks'].append(row)
        if row['printed_DIK_4_8']!=direct:out['printed_formula_counterexamples'].append(row)
out['total_weight_checks']=len(out['weight_checks'])
out['all_factorization_and_direct_weight_checks_passed']=True
print(json.dumps(out,indent=2))

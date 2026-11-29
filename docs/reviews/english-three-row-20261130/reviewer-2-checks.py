from functools import lru_cache
from collections import defaultdict
from itertools import product

def add(a,b):
    z=[0]*max(len(a),len(b))
    for i,x in enumerate(a): z[i]+=x
    for i,x in enumerate(b): z[i]+=x
    return z
def shift(a,n): return [0]*n+list(a)
def mul(a,b):
    z=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b): z[i+j]+=x*y
    return z
def sub(a,b): return add(a,[-x for x in b])
def val(a,i): return a[i] if 0<=i<len(a) else 0
def same(a,b): return all(val(a,i)==val(b,i) for i in range(max(len(a),len(b))))
@lru_cache(None)
def G(n,k):
    if k<0 or k>n: return (0,)
    if k==0 or k==n: return (1,)
    return tuple(add(G(n-1,k),shift(G(n-1,k-1),n-k)))
def weights(a,b):
    # One DP factor per monomial type; its exponent records its multiplicity.
    # Third coordinates above two cannot contribute to the queried weights.
    dp={(0,0,0):1}
    for k in range(3):
        for j in range(a-k+1):
            nxt=defaultdict(int)
            for (n,s,c),v in dp.items():
                for m in range(b-n+1):
                    if c+m*k<=2: nxt[n+m,s+m*j,c+m*k]+=v
            dp=nxt
    return [[dp.get((b,s,c),0) for s in range(a*b+1)] for c in range(3)]

cases=0
for a in range(4,9):
    for b in range(4,10):
        ms=weights(a,b)
        g0=G(a+b,b)
        g1=mul([1]*a,G(a+b-1,b-1))
        g2=add(mul([1]*(a-1),G(a+b-1,b-1)),mul(G(a+1,2),G(a+b-2,b-2)))
        assert all(same(u,v) for u,v in zip(ms,[g0,g1,g2]))
        lhs=add(sub(shift(ms[2],1),add(ms[1],shift(ms[1],1))),ms[0])
        rhs=shift(mul(G(b-1,2),G(a+b-2,b)),3)
        assert same(lhs,rhs)
        p=mul(G(b-1,2),G(a+b-2,b))
        for r in range(2,(a*b-2)//2+1):
            w=val(ms[2],r)-val(ms[2],r-1)-val(ms[1],r+1)+val(ms[1],r-1)+val(ms[0],r+1)-val(ms[0],r)
            assert w==val(p,r-2)-val(p,r-3)
            cases+=1
        if a==b==4:
            terms=[val(ms[2],3),val(ms[2],2),val(ms[1],4),val(ms[1],2),val(ms[0],4),val(ms[0],3)]
            bad2=add(mul([1]*(a-1),G(a+b-1,b-1)),mul(add([1]*a,shift(G(a,2),1)),G(a+b-2,b-2)))
            bad=val(bad2,3)-val(bad2,2)-val(ms[1],4)+val(ms[1],2)+val(ms[0],4)-val(ms[0],3)
            # Evaluate the simplified printed Proposition 4.8 itself at q^(r+1).
            first=mul(shift(mul(sub([1],shift([1],a)),sub(sub([1,1],shift([1],2)),shift([1],a))),1),G(a+b-2,b-2))
            first=mul(first,[1,0,1,0,1])  # geometric series for 1/(1-q^2), through q^4
            second=sub(shift(G(a+b-1,b-1),a+1),G(a+b-1,b-1))
            third=sub(G(a+b,b),shift(G(a+b,b),1))
            assert val(add(add(first,second),third),4)==bad==3
            print('a=b=4, r=3: Weyl-lemma-order terms',terms,'true multiplicity',1,'printed multiplicity',bad)
print('All three full weight polynomials, factorization and Weyl formula: 30 parameter pairs,',cases,'admissible shapes passed')
for b in range(4,101):
    p=mul(G(b-1,2),G(b+2,b))
    for r in range(2,2*b):
        n=sum(0<=r-2-2*j-2*k<=min(2*b-6-4*j,2*b-4*k) for j in range((b-3)//2+1) for k in range(b//2+1))
        assert n==val(p,r-2)-val(p,r-3)
print('a=4 lattice-pair formula: every admissible r for b=4..100 passed')
def err(a,b): return mul(sub([1]*a,[int(i%2==0) for i in range(2*a-1)]),G(a+b-2,b-2))
for a in range(4,10):
    for b in range(4,10): assert same(err(a,b),err(b,a))
print('Source weight-error symmetry: all 36 pairs a,b=4..9 passed')

@lru_cache(None)
def parts(k,m=None):
    if k==0: return ((),)
    if m is None: m=k
    return tuple((j,)+p for j in range(min(k,m),0,-1) for p in parts(k-j,j))
@lru_cache(None)
def leaves(n,k):
    if k==1: return ((n,),)
    out=[]
    for mu in parts(k):
        children=[]
        for j in sorted(set(mu)):
            c=(n+2)*j-2*sum(min(x,j) for x in mu)
            d=mu.count(j)
            if c<0: break
            children.append(leaves(c,d))
        else:
            for ls in product(*children): out.append(sum(ls,()))
    # Retain duplicates: equal leaf lists can represent different trees.
    return tuple(out)
def marked(ds,h):
    if h<0: return 0
    dp={0:1}; s=ds[0]
    for d in ds[1:]:
        nxt=defaultdict(int)
        for k,v in dp.items():
            for j in range(min(s-2*k,d,h-k)+1): nxt[k+j]+=v
        dp=nxt; s+=d
    return dp.get(h,0)
for n in range(7):
    for k in range(1,8):
        acc=[0]*(n*k+1)
        for ds in leaves(n,k):
            sigma=n*k-sum(ds)
            assert sigma>=0 and sigma%2==0
            p=[1]
            for d in ds: p=mul(p,[1]*(d+1))
            for i,v in enumerate(p): acc[sigma//2+i]+=v
        assert acc==list(G(n+k,k))
print('Repaired KOH expansion: all 49 types n=0..6,k=1..7 passed')
checks=0
for a in range(4,8):
    for b in range(4,8):
        D=a*b-6; p=mul(G(b-1,2),G(a+b-2,b))
        for r in range(2,(a*b-2)//2+1):
            t=r-2; c=0
            for l1 in leaves(b-3,2):
                for l2 in leaves(a-2,b):
                    ds=l1+l2; delta=(D-sum(ds))//2
                    c+=marked(ds,t-delta)
            assert c==p[t]-(p[t-1] if t else 0),(a,b,r,c)
            checks+=1
print('Repaired marked-tree positive count:',checks,'admissible shapes a,b=4..7 passed')

from itertools import permutations, combinations_with_replacement
from fractions import Fraction
from collections import Counter

def sign(p):
    return (-1)**sum(p[i]>p[j] for i in range(len(p)) for j in range(i+1,len(p)))

def fixed_vertices(a,b,lam):
    ans=[]
    for p in permutations(range(len(lam))):
        w=tuple(lam[i]+p[i]-i for i in range(len(lam)))
        if all(x>=0 and x%b==0 for x in w):
            alpha=tuple(x//b for x in w)
            assert sum(alpha)==a
            ans.append((p,sign(p),alpha))
    return ans

for a,b,lam in [(4,4,(15,1)),(5,4,(7,5,4,4))]:
    v=fixed_vertices(a,b,lam)
    assert len(v)==1 and v[0][1]==-1
    print('Column-permutation-fixed signed vertices:',a,b,lam,v)

cases=0
for a in range(4,9):
    for b in range(4,8):
        for k in range(2,min(b,a-1)+1):
            lam=(b*(a-k+1)-1,b+1)+(b,)*(k-2)
            assert sum(lam)==a*b and all(lam[i]>=lam[i+1]>0 for i in range(k-1))
            v=fixed_vertices(a,b,lam)
            p=(1,0)+tuple(range(2,k))
            alpha=(a-k+1,)+(1,)*(k-1)
            assert v==[(p,-1,alpha)]
            cases+=1
print('General fixed-point obstruction family verified:',cases,'parameter triples')

# For lambda=(ab-1,1), fixed even objects are indexed by fixed blocks;
# the unique odd object is fixed by every block permutation.
b=4
signed_fixed=[sum(p[i]==i for i in range(b))-1 for p in permutations(range(b))]
assert min(signed_fixed)==-1 and sum(signed_fixed)==0
print('Burnside fixed signed counts at a=b=4, lambda=(15,1):',sorted(signed_fixed))
print('Burnside signed average:',Fraction(sum(signed_fixed),len(signed_fixed)))

def sorted_crystal(js,a,which):
    # Standard B(a) signature: -^j +^(a-j), cancel adjacent +-,
    # e acts on rightmost remaining -, f on leftmost remaining +.
    stack=[]
    for col,j in enumerate(js):
        for sg in ['-']*j+['+']*(a-j):
            if sg=='-' and stack and stack[-1][0]=='+': stack.pop()
            else: stack.append((sg,col))
    residual=[t for t in stack if t[0]==('-' if which=='e' else '+')]
    if not residual: return None
    col=(residual[-1] if which=='e' else residual[0])[1]
    out=list(js);out[col]+=(-1 if which=='e' else 1)
    return tuple(sorted(out,reverse=True))

u=(2,2,0,0)
e=sorted_crystal(u,4,'e');fe=sorted_crystal(e,4,'f')
assert e==(2,1,0,0) and fe==(3,1,0,0) and fe!=u
print('Sort-after-crystal failure:',u,'e:',e,'f(e):',fe)

def wt(M): return tuple(sum(c[i] for c in M) for i in range(len(M[0])))
def least_descent_donor(p,M):
    # Descending means remove an inversion of consecutive values.
    for s in range(len(p)-1):
        i=p.index(s+1);j=p.index(s)
        if i<j: break
    else: return None
    q=list(p);q[i],q[j]=q[j],q[i]
    h=next(h for h,c in enumerate(M) if c[i])
    T=list(M);c=list(T[h]);c[i]-=1;c[j]+=1;T[h]=tuple(c)
    return tuple(q),tuple(sorted(T))

a=b=4;lam=(11,2,2,1);p=(1,0,2,3)
M1=((0,1,2,1),(4,0,0,0),(4,0,0,0),(4,0,0,0))
M2=((1,0,2,1),(3,1,0,0),(4,0,0,0),(4,0,0,0))
assert M1!=M2
for M in [M1,M2]:
    assert M==tuple(sorted(M)) and len(M)==b
    assert all(sum(c)==a for c in M)
    assert wt(M)==tuple(lam[i]+p[i]-i for i in range(4))
assert least_descent_donor(p,M1)==least_descent_donor(p,M2)
print('Same-permutation, same-root least-donor collision:',p,M1,M2,'->',least_descent_donor(p,M1))

# A unit graph need not satisfy the stronger normalized matching property.
a=b=5
ranks={r:[] for r in [5,6]}
for M in combinations_with_replacement(range(a+1),b):
    if sum(M) in ranks: ranks[sum(M)].append(M)
U=(1,1,1,1,1);N=set()
for i,j in enumerate(U):
    if j<a:
        T=list(U);T[i]+=1;N.add(tuple(sorted(T)))
assert len(N)==1 and len(ranks[5])==7 and len(ranks[6])==9
print('Normalized-expansion failure: 5x5 rectangle rank sizes 7,9; singleton',U,'has neighbors',sorted(N),'instead of required ratio',Fraction(9,7))

# Natural donor-letter flow does not have unit target capacities.
T=((1,3),(2,2),(3,1),(4,0));lam=(10,6);load=Fraction()
probabilities=[]
for beta in sorted(set(T)):
    if beta[1]==0: continue
    gamma=(beta[0]+1,beta[1]-1)
    U=list(T);U.remove(beta);U.append(gamma);U=tuple(sorted(U));m=Counter(U)
    prob=Fraction(m[gamma]*gamma[0],lam[0]+1)
    load+=prob;probabilities.append(prob)
assert probabilities==[Fraction(4,11),Fraction(6,11),Fraction(8,11)] and load==Fraction(18,11)>1
print('Uniform donor-letter flow capacity failure:',probabilities,'sum=',load)
print('All independent route-obstruction checks passed.')

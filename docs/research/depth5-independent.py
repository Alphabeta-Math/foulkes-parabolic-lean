from collections import defaultdict, Counter
from functools import lru_cache
from fractions import Fraction
from itertools import combinations
import json

def canon(P): return tuple(sorted(tuple(sorted(B)) for B in P))
def partitions(xs):
    if not xs: yield (); return
    x,*ys=xs
    for P in partitions(ys):
        yield canon(((x,),)+P)
        for h in range(len(P)):
            yield canon(P[:h]+(tuple(sorted(P[h]+(x,))),)+P[h+1:])

a=b=4;r=5
bases=sorted(P for P in partitions(list(range(r))) if all(2<=len(B)<=a for B in P) and len(P)<=b)
@lru_cache(None)
def reduce_singletons(P):
    ss=[B[0] for B in P if len(B)==1]
    if not ss: return {P:1}
    i=min(ss);rho=tuple(B for B in P if B!=(i,));z=defaultdict(int)
    for h,B in enumerate(rho):
        if len(B)<a:
            Q=canon(rho[:h]+(tuple(sorted(B+(i,))),)+rho[h+1:])
            for X,c in reduce_singletons(Q).items(): z[X]-=c
    return {X:c for X,c in z.items() if c}

signatures=Counter()
for i in range(r):
    for rho in partitions([j for j in range(r) if j!=i]):
        if len(rho)>b or any(len(B)>a for B in rho): continue
        z=defaultdict(int)
        for h,B in enumerate(rho):
            if len(B)<a:
                Q=canon(rho[:h]+(tuple(sorted(B+(i,))),)+rho[h+1:])
                for X,c in reduce_singletons(Q).items(): z[X]+=c
        if len(rho)<b:
            for X,c in reduce_singletons(canon(rho+((i,),))).items(): z[X]+=c
        signatures[tuple(z.get(P,0) for P in bases)]+=1
assert len(bases)==10 and signatures==Counter({(0,)*10:70,(2,)*10:5})

def rank(A):
    A=[[Fraction(x) for x in row] for row in A]
    n=len(A);m=len(A[0]) if n else 0;h=0
    for j in range(m):
        pivot=next((i for i in range(h,n) if A[i][j]),None)
        if pivot is None: continue
        A[h],A[pivot]=A[pivot],A[h];v=A[h][j]
        A[h]=[x/v for x in A[h]]
        for i in range(h+1,n):
            if A[i][j]:
                v=A[i][j];A[i]=[x-v*y for x,y in zip(A[i],A[h])]
        h+=1
        if h==n:break
    return h

cells=[]
for size in range(r+1):
    cells.append([(I,P) for I in combinations(range(r),size) for P in partitions(list(I)) if len(P)<=b and all(len(B)<=a for B in P)])
Ds=[]
for size in range(r):
    target={v:i for i,v in enumerate(cells[size+1])};D=[[0]*len(cells[size]) for _ in target]
    for col,(I,rho) in enumerate(cells[size]):
        for i in range(r):
            if i in I: continue
            J=tuple(sorted(I+(i,)));sg=(-1)**J.index(i)
            for h,B in enumerate(rho):
                if len(B)<a:
                    P=canon(rho[:h]+(tuple(sorted(B+(i,))),)+rho[h+1:]);D[target[J,P]][col]+=sg
            if len(rho)<b:
                P=canon(rho+((i,),));D[target[J,P]][col]+=sg
    Ds.append(D)
for A,B in zip(Ds,Ds[1:]):
    assert all(sum(B[i][j]*A[j][h] for j in range(len(A)))==0 for i in range(len(B)) for h in range(len(A[0])))
ranks=[rank(D) for D in Ds]
dims=[len(C) for C in cells]
assert dims==[1,5,20,50,75,50] and ranks==[1,4,16,34,41]
cohom=[dims[i]-(ranks[i-1] if i else 0)-(ranks[i] if i<len(ranks) else 0) for i in range(len(dims))]
assert cohom==[0,0,0,0,0,9]

# The action on ten 2-subsets has no fixed point at a five-cycle.
cycle=lambda x:(x+1)%5
fixed=sum(tuple(sorted(map(cycle,B)))==B for B in combinations(range(5),2))
assert fixed==0

out={'a':4,'b':4,'r':5,'no_singleton_generators':10,'all_insertion_relations_checked':75,'reduced_relations':[{'coefficients':list(v),'count':n} for v,n in signatures.items()],'augmented_cochain_dimensions':dims,'coboundary_ranks_exact_rational':ranks,'reduced_cohomology_dimensions':cohom,'S5_module':'S^(4,1) direct sum S^(3,2)','five_cycle_character':fixed-1}
print(json.dumps(out,indent=2))

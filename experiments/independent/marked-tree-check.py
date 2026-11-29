"""PPS KOH-tree-pair and fusion-mark positive count, with exact checks."""
import itertools,json
from collections import Counter
from functools import cache
# Reuse only elementary Gaussian polynomial arithmetic; this import has no output
# because we load the prefix before its test driver.
from pathlib import Path
source=Path(__file__).with_name('third-row-two-check.py').read_text()
exec(source.split("out={'factorization_cases'")[0])

@cache
def partitions(k,largest=None):
    if k==0:return ((),)
    if largest is None:largest=k
    return tuple((j,)+tail for j in range(min(k,largest),0,-1)
                 for tail in partitions(k-j,j))

@cache
def koh(n,k):
    """Counter[(shift, ordered DFS leaf labels)] = number of KOH trees."""
    assert n>=0 and k>=1
    if k==1:return Counter({(0,(n,)):1})
    ans=Counter()
    for mu in partitions(k):
        children=[]
        for j in sorted(set(mu)):
            child_n=(n+2)*j-2*sum(min(j,p) for p in mu)
            child_k=mu.count(j)
            if child_n<0:break
            children.append(koh(child_n,child_k))
        else:
            shift0=2*sum(i*p for i,p in enumerate(mu))
            for picks in itertools.product(*(c.items() for c in children)):
                delta=shift0+sum(key[0] for key,value in picks)
                labels=sum((key[1] for key,value in picks),())
                mult=math.prod(value for key,value in picks)
                assert 2*delta+sum(labels)==n*k
                ans[(delta,labels)]+=mult
    return ans

def mark_counts(labels):
    """Count marks 0=k1<=...<=kL with the PPS Lemma4.2 bounds."""
    counts={0:1};used=labels[0]
    for d in labels[1:]:
        new=Counter()
        for prev,mult in counts.items():
            for step in range(min(used-2*prev,d)+1):new[prev+step]+=mult
        counts=dict(new);used+=d
    return counts

def marked_pair_counts(a,b):
    counts=Counter();descriptions=[]
    for ((d1,L1),m1),((d2,L2),m2) in itertools.product(koh(b-3,2).items(),koh(a-2,b).items()):
        delta=d1+d2;labels=L1+L2
        assert 2*delta+sum(labels)==a*b-6
        for s,c in mark_counts(labels).items():counts[delta+s]+=m1*m2*c
        if a==b==4:descriptions.append(dict(first_tree_shift=d1,first_tree_leaves=L1,
            second_tree_shift=d2,second_tree_leaves=L2,tree_pair_multiplicity=m1*m2,
            fusion_mark_counts=mark_counts(labels)))
    return counts,descriptions

checks=[];example=None
for a,b in itertools.product(range(4,9),repeat=2):
    F=mul(gaussian(b-1,2),gaussian(a+b-2,b))
    counts,desc=marked_pair_counts(a,b)
    rows=[]
    for t in range((a*b-6)//2+1):
        expected=F.get(t,0)-F.get(t-1,0)
        assert counts[t]==expected,(a,b,t,counts[t],expected)
        rows.append(dict(r=t+2,marked_tree_pairs=counts[t],coefficient_difference=expected))
    checks.append(dict(a=a,b=b,valid_r_checks=len(rows),passed=True,
                       first_tree_count=sum(koh(b-3,2).values()),
                       second_tree_count=sum(koh(a-2,b).values())))
    if a==b==4:example=dict(a=a,b=b,counts=rows,tree_pair_leaf_data=desc)
print(json.dumps(dict(cases=checks,total_r_checks=sum(c['valid_r_checks'] for c in checks),
                     example=example,all_passed=True),indent=2))

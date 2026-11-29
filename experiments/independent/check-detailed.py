import itertools, math, json
from collections import Counter
from fractions import Fraction

def comp(p,q): return tuple(p[q[i]] for i in range(len(p)))
def inv(p): return tuple(p.index(i) for i in range(len(p)))
def conj(p,g): return comp(comp(inv(g),p),g)
def cycles(p):
    seen=set(); out=[]
    for i in range(len(p)):
        if i not in seen:
            c=[]; j=i
            while j not in seen: seen.add(j);c.append(j);j=p[j]
            out.append(c)
    return out
def typ(p): return tuple(sorted(map(len,cycles(p)),reverse=True))
def sgn(p): return (-1)**(len(p)-len(cycles(p)))
def chars(p):
    ans={'trivial':1,'sign':sgn(p)}
    if len(p)==3: ans['standard']=sum(p[i]==i for i in range(3))-1
    return ans
def reps(ps):
    d={}
    for p in ps: d.setdefault(typ(p),p)
    return list(d.values())
out=[]
comparisons=[]
for a,b in itertools.product([2,3],[2,3]):
    m=a-1; Q=list(itertools.permutations(range(b))); S=list(itertools.permutations(range(m*b)))
    local=list(itertools.permutations(range(m)))
    T={}
    for sigma in Q:
        for gs in itertools.product(local,repeat=b):
            # t sends (i,u) to (sigma(i),g_i(u)); this fixes the top quotient unambiguously.
            t=tuple(m*sigma[i]+gs[i][u] for i in range(b) for u in range(m))
            T[t]=(sigma,gs)
    inner=['trivial','sign']+(['standard'] if a==3 else [])
    for v in inner:
        def trace_E(t):
            sigma,gs=T[t]
            if v=='trivial' or m==1: return 1
            if v=='sign': return math.prod(sgn(g) for g in gs)
            result=1
            for c in cycles(sigma):
                p=tuple(range(m))
                for i in c: p=comp(gs[i],p)
                result*=2 if p==tuple(range(m)) else 0
            return result
        for w in chars(Q[0]):
            checked=0; dimension=None
            for x,y in itertools.product(reps(Q),reps(S)):
                # Direct induction from the concrete graph L in Q x S.
                direct=0; rhs={mu:0 for mu in chars(x)}
                for z in S:
                    t=conj(y,z)
                    if t not in T: continue
                    sigma,_=T[t]; wt=trace_E(t)*chars(sigma)[w]
                    direct+=sum(conj(x,q)==sigma for q in Q)*wt
                    for mu in rhs: rhs[mu]+=wt*chars(sigma)[mu]
                direct=Fraction(direct,len(T))
                indirect=sum(chars(x)[mu]*Fraction(value,len(T)) for mu,value in rhs.items())
                assert direct==indirect,(a,b,v,w,x,y,direct,indirect)
                comparisons.append(dict(a=a,b=b,V=v,W=w,
                    first_cycle_type=typ(x),second_cycle_type=typ(y),
                    direct_numerator=direct.numerator,direct_denominator=direct.denominator,
                    formula_numerator=indirect.numerator,formula_denominator=indirect.denominator,
                    passed=direct==indirect))
                checked+=1
                if typ(x)==(1,)*b and typ(y)==(1,)*(m*b): dimension=int(direct)
            expected=math.factorial(m*b)//math.factorial(m)**b * ((2 if v=='standard' else 1)**b)*chars(Q[0])[w]
            assert dimension==expected
            out.append(dict(a=a,b=b,V=v,W=w,class_pairs=checked,dimension=dimension,passed=True))
print(json.dumps({'tests':out,'total_character_class_checks':sum(t['class_pairs'] for t in out),'comparisons':comparisons},indent=2))

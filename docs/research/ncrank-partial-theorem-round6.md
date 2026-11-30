# An exact base family for the root-edge Hall problem

This note proves a supported injection for every one-row irreducible in every rank. It does not prove the corresponding assertion for arbitrary irreducibles or for Foulkes modules, and no novelty claim is made.

Let \(N\ge1\), let \(V=\operatorname{Sym}^N(\mathbb C^k)\), and let \(\lambda\vdash N\) be dominant. For \(p\in S_k\), use the coefficient weight
\[
\mu(p)_i=\lambda_i+p_i-i.
\]
The relevant weight space is nonzero precisely when every coordinate of \(\mu(p)\) is nonnegative, and then it is one-dimensional, spanned by the monomial \(x^{\mu(p)}\). Thus feasibility is exactly
\[
p_i\ge i-\lambda_i.
\]

Put \(\ell=\ell(\lambda)\). For \(i>\ell\), feasibility forces \(p_i=i\): first \(p_k=k\), then \(p_{k-1}=k-1\), and so on. The remaining permutation permutes \(1,\ldots,\ell\). If \(\ell=1\), the identity is the only feasible permutation, so the odd space is zero.

Suppose \(\ell\ge2\). For every remaining row,
\[
i-\lambda_i\le\ell-1.
\]
Therefore swapping the two fixed consecutive values \(\ell-1,\ell\) preserves feasibility for every feasible permutation. It reverses permutation parity and is a fixed-point-free involution on feasible permutations.

This involution uses an allowed unit-root edge. Indeed, in the row \(j\) currently carrying the higher value \(\ell\), the monomial exponent is
\[
\mu(p)_j=\lambda_j+\ell-j\ge1,
\]
because \(j\le\ell\) and \(\lambda_j\ge1\). Transferring one unit from that row to the row carrying \(\ell-1\) is therefore nonzero and gives exactly the weight of the swapped permutation.

Retain just these permutation/root blocks and map each odd one-dimensional fiber to its paired even fiber. Every block is nonzero and the blocks have distinct targets. This is an injective odd-to-even operator supported entirely on allowed unit edges. Consequently, for every family of subspaces \(U_p\) of the odd fibers,
\[
\sum_{p\text{ odd}}\dim U_p
\le
\sum_{q\text{ even}}
\dim\!\left(\sum_{p\sim q}E_{q,p}U_p\right).
\]
Here each \(U_p\) is either zero or its entire one-dimensional fiber. The inequality follows directly from the injection, not from finite testing or from an operator-scaling algorithm.

The same result holds for polynomial determinant twists \(\det^c\otimes\operatorname{Sym}^N\), taking a dominant target \(\lambda\) of total degree \(ck+N\). If \(\lambda_k<c\), every relevant fiber is zero, because its last coordinate is at most \(\lambda_k<c\). Otherwise subtract \((c^k)\) from the target weight and apply the proof above. For \(N=0\), after the same shift only the identity permutation has a nonzero fiber, so the odd space is again zero.

It also holds for \(\det^N\otimes(\operatorname{Sym}^N)^*\), of highest weight \((N^{k-1},0)\), and their determinant twists. If \(\lambda_1>N\), every relevant fiber is zero. Otherwise define
\[
\lambda'_i=N-\lambda_{k+1-i},\qquad
p'_i=k+1-p_{k+1-i}.
\]
Then \(\lambda'\vdash N\), \(\operatorname{sgn}(p')=\operatorname{sgn}(p)\), and coordinatewise complementation followed by reversal sends the coefficient weight to
\[
N-\mu(p)_{k+1-i}=\lambda'_i+p'_i-i.
\]
It preserves the allowed consecutive-value unit-edge condition. The preceding matching therefore transfers to this dual family.

The missing general step is substantial. Weight spaces of arbitrary irreducibles can have dimension greater than one, and opposite fibers on one such permutation edge need not have equal dimensions. There is no proved tensor-product or Cartan-product closure theorem here.

# Exact rank-one dynamical-Weyl identity for the residual overlap

Let \(E,F,H\) be an \(\mathfrak{sl}_2\)-triple and use the Weyl representative \(g\) acting on divided-power vectors of a highest-weight \(L\) summand by \(g v_r=(-1)^r v_{L-r}\). Fix integers \(m,h\ge1\), and restrict to the weight \(w=m+h\). On a summand of highest weight \(w+2r\), direct divided-power calculation gives
\[
E^m g=(m!/h!)F^h B(m-1),
\]
where the classical Etingof–Varchenko operator satisfies
\[
B(m-1)|_{V_{w+2r}[w]}
=(-1)^r\frac{(m+1)_r}{(h+1)_r}.
\]
On this fixed weight space its inverse is \(B(h-1)\). Hence the exact equivalent formula is
\[
g^{-1}F^h=(-1)^m\frac{h!}{m!}F^m B(h-1),
\qquad
B(h-1)=\sum_{r\ge0}\frac{(-1)^rF^rE^r}{r!(m+1)_r}.
\]
The sum is finite on any finite-dimensional module. Its denominators are nonzero. These formulas follow from Corollary 8(iii), Proposition 12, and Proposition 14 of Etingof–Varchenko, *Dynamical Weyl Groups and Applications*, arXiv:math/0011001, PDF pages 11–13.

For the adjacent residual-line problem take \(h=k-1-t\) in zero-based row indexing and \(m=\lambda_t-\lambda_{t+1}+1\). This identifies the previously unspecified string-dependent factor with an actual shifted extremal-projector series. It does not prove that its matrix coefficient between the two changed-Levi highest lines is nonzero. Neither invertibility of \(B\) nor nonvanishing of an ordinary Mickelsson step can be substituted for that projected-coefficient assertion.

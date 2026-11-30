# Compact-metric compressed CE operator: exact rank-three proof

Status: the argument below proves injectivity for every finite-dimensional polynomial GL(3,C) coefficient module equipped with a positive U(3)-invariant Hermitian form, at every dominant integral weight. It does not prove the corresponding assertion for GL(k), k >= 4, and does not supply an intrinsic positive plethysm rule. No Lean acceptance or worldwide novelty is claimed.

## Definition and metric correction

Let V be a finite-dimensional polynomial GL(k,C) module, or more generally a finite-dimensional module with a positive Hermitian inner product invariant under U(k). Write E_ij for the standard Lie algebra action. Then E_ij^* = E_ji. The orbit-monomial basis of Sym^b(Sym^a C^k) is generally not orthonormal for this metric. Declaring that raw basis orthonormal, as in the earlier diagnostic, gives a different compressed operator. Its full CE Hodge theory remains valid, but it is not the natural compact-metric operator considered here.

Order positive roots (i,j), i<j, lexicographically, with rows indexed 0,...,k-1. For p in S_k, let S(p)={(i,j):p_i>p_j}, and let eta_p be the ordered exterior product of the dual positive-root vectors indexed by S(p). These are the transitive-tournament harmonic spinors for trivial coefficients. At total weight lambda, the corresponding coefficient space is V_(lambda+p-id).

Let P be orthogonal projection onto their span in the spinor factor. Define Q=P(d_action+d_action^*)P. Adding root (i,j) has sign (-1)^(number of earlier roots in S(p)), and acts by E_ij on V. Removing it has the same insertion/removal sign and acts by E_ji. A one-root toggle remains a transitive tournament precisely when |p_i-p_j|=1. Thus Q has exactly the consecutive-value unit-root support.

This definition is natural for invariant coefficient submodules and orthogonal direct sums. Full CE Hodge injectivity does not by itself imply Q injectivity.

## Exact GL(3) matrix

Put alpha=(1,-1,0), beta=(0,1,-1), gamma=alpha+beta. Abbreviate

E_alpha=E_01, E_beta=E_12, E_gamma=E_02,
F_alpha=E_10, F_beta=E_21, F_gamma=E_20.

The root order is alpha,gamma,beta. Odd spinors, in the order p=102,021,210, have coefficient vectors

x in V_(lambda+alpha), y in V_(lambda+beta), z in V_(lambda+2 gamma).

Even spinors, in the order p=012,120,201, have coefficient spaces of weights lambda, lambda+gamma+beta, lambda+alpha+gamma. Direct exterior insertion/removal gives

Q_odd(x,y,z) = (
  F_alpha x + F_beta y,
  E_gamma y + F_alpha z,
  -E_gamma x + F_beta z
).

This formula holds when some weight spaces are zero, by interpreting their vectors as zero.

## Injectivity proof

Assume Q_odd(x,y,z)=0. Then

(1) F_alpha x + F_beta y = 0,
(2) E_gamma y = -F_alpha z,
(3) E_gamma x = F_beta z.

The matrix-unit commutators are

[E_gamma,F_alpha]=-E_beta,
[E_gamma,F_beta]=E_alpha,
[F_alpha,F_beta]=-F_gamma,
[F_gamma,F_beta]=0,
[F_beta,E_alpha]=0.

Apply E_gamma to (1), substitute (2)-(3), and use the first three identities. This yields

(4) F_gamma z = E_alpha y - E_beta x.

Apply F_gamma to (3), use (4), commute F_beta with E_alpha, and finally use (1):

F_gamma E_gamma x
 = F_gamma F_beta z
 = F_beta F_gamma z
 = F_beta(E_alpha y-E_beta x)
 = E_alpha F_beta y-F_beta E_beta x
 = -E_alpha F_alpha x-F_beta E_beta x.

Therefore

(F_gamma E_gamma + E_alpha F_alpha + F_beta E_beta)x = 0.

Take its Hermitian inner product with x. Each term is positive semidefinite, because E_r^*=F_r. Hence

||E_gamma x||^2 + ||F_alpha x||^2 + ||E_beta x||^2 = 0.

In particular F_alpha x=0. Let H_alpha=[E_alpha,F_alpha]. Its eigenvalue on x is lambda_alpha+2, where lambda_alpha=lambda_0-lambda_1 >= 0. The sl2 norm identity gives

||F_alpha x||^2 = ||E_alpha x||^2 + (lambda_alpha+2)||x||^2.

Thus x=0. Equation (1) now says F_beta y=0. The H_beta eigenvalue on y is lambda_beta+2>0, so the same norm identity gives y=0. Equation (2) now says F_alpha z=0. The H_alpha eigenvalue on z is lambda_alpha+2>0, so z=0. Consequently Q_odd is injective.

The proof only requires lambda_alpha>-2 and lambda_beta>-2, but the dominant-weight case is the intended application.

## Consequences and limits

For k=2, Q_odd is simply F_alpha:V_(lambda+alpha)->V_lambda, and the same positive-coroot norm identity proves injectivity. For k=1 there is no odd spinor space.

Hence the consecutive-value unit-root graph for Sym^b(Sym^a C^k) satisfies Hall's condition for every a,b and every dominant lambda when k<=3. Indeed the natural compact-metric Q is an injective odd-to-even matrix in the orbit-monomial bases, and each nonzero entry is supported on a one-column unit transfer. Any subset of columns of an injective matrix has at least as many supporting rows. This proves the support conjecture in rank three by an operator argument, not by finite tests.

This does not define a combinatorial matching, intrinsic survivors, or a full uniform positive Specht rule. In particular, replacing this theorem by generic maximum matching as the final object definition is not proposed.

## Source status and reproducibility

The calculation is a local derivation using matrix-unit commutators and compact-unitary sl2 norm identities. No external source is asserted to contain this exact compressed-Q theorem. The earlier identification of trivial-coefficient harmonic root wedges uses Kostant, Lie Algebra Cohomology and the Generalized Borel-Weil Theorem, Annals of Mathematics 74 (1961), Theorem 5.14, printed pp.362-363. Those pages were visually read from /tmp/foulkes-global-kostant61.pdf; the rest of the paper was not newly audited.

The natural-metric diagnostic implementation is /tmp/foulkes-q-mixed-sym.py. It acts on Sym^r(V) tensor Sym^s(V*) by E_ij=x_i partial_(x_j)-y_j partial_(y_i), and uses E_ji for the compact adjoint. It does not use the Euclidean transpose from /tmp/foulkes-global-ce-compression-round2.py. Its finite tests are supplementary and are not the proof above.

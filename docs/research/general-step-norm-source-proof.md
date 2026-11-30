# Verified general highest-line step norm

Let W_nu be a finite-dimensional rational GL_n(C) irreducible with positive U(n)-invariant Hermitian form. Write nu=(nu_0>=...>=nu_(n-1)). Let v_mu be any nonzero highest vector for the Levi on rows1,...,n-1, with Levi highest weight mu=(B,mu_2,...,mu_(n-1)) satisfying

nu_0>=B>=nu_1>=mu_2>=nu_2>=...>=mu_(n-1)>=nu_(n-1).

All row indices in E are zero-based. Put F=E_10. It commutes with every positive Levi root E_ij, 1<=i<j<=n-1. Thus Fv_mu is itself a Levi-highest vector of weight mu+e_1, without applying a projection. Its norm is

||Fv_mu||²/||v_mu||²
= (nu_0-B)(B-nu_1+1) product_(i=2)^(n-1) [(B-nu_i+i)/(B-mu_i+i)].

This is positive for B<nu_0, and zero at B=nu_0.

## Exact primary-source proof and shifts

Use Molev, *Gelfand–Tsetlin bases for classical Lie algebras*, arXiv:math/0211289, local /tmp/lts-next-problem-20261130/molev-gt.pdf. Move our distinguished row0 to the last position, retaining the Levi order1,...,n-1. In Molev's one-based row convention, F becomes E_(1,n). The permutation of coordinates preserves the compact Hermitian adjoint convention.

1. Molev Equation2.9, printedp10/PDF12, has z_(1,n)=E_(1,n), since all nonempty lowering chains and denominator factors disappear for i=1. Equation2.17, printedp15/PDF17, states the same normalized-projector identity.
2. Equation2.27, printedp17/PDF19, defines canonical nonzero highest vectors ξ_mu by commuting z_(n,i) operators. Equation2.18 (printedp16/PDF18) implies exactly z_(n,1) ξ_(mu+e_1)=ξ_mu, with no coefficient, whenever B<nu_0.
3. Lemma2.13, Equation2.28, printedp17/PDF19, gives
   E_(1,n) ξ_mu = c_mu ξ_(mu+e_1),
   c_mu = - product_(j=1)^n (B-(nu_(j-1)-j+1))
        = (nu_0-B) product_(i=1)^(n-1)(B-nu_i+i).
4. Equation2.17 says z_(n,1)=p E_(n,1) product_(i=2)^(n-1)(h_1-h_i), where p is the Levi extremal projection and h_i=E_ii-i+1. The Cartan product is on the RIGHT. Therefore on the TARGET vector ξ_(mu+e_1), it equals
   D_plus = product_(i=2)^(n-1)(B-mu_i+i).
   Evaluating this factor at the source weight B instead would give the wrong shift.
5. The source explicitly identifies pE_(n,i) and pE_(i,n) as adjoint on the highest-vector subspace, printedp18/PDF20. The compact form has E_ij*=E_ji, printedp10/PDF12. Thus pE_(n,1)F ξ_mu=(c_mu/D_plus)ξ_mu, and pairing with ξ_mu gives the stated norm ratio. This proof needs no identification of a GT basis with tensor-product weight lines and no choice of reduced Wigner phase.

The canonical ξ_mu spans the unique highest line by multiplicity-free branching (Theorem2.1, printedp8/PDF10), so the norm identity holds for every nonzero normalization of v_mu. All denominator factors are positive: B>=mu_i and i>=2.

## GL4 iteration

Put p=nu_0-nu_1, q=nu_1-nu_2, r=nu_2-nu_3, C=nu_2+s, D=nu_3+t. Start at B=nu_1 with any nonzero old-Levi-highest w of type(nu_1,C,D). The step from B=nu_1+j has norm ratio

(p-j)(j+1)(q+j+2)(q+r+j+3)/[(q-s+j+2)(q+r-t+j+3)].

Consequently, for 0<=j<=p,

||F^j w||²/||w||²
= p_falling(j) j! (q+2)_j(q+r+3)_j / [(q-s+2)_j(q+r-t+3)_j].

Here (x)_j is the rising factorial. The j=p+1 vector vanishes. An exact targeted GT check for nu=(10,4,2,0), old tail(C,D)=(3,0), confirms the successive ratios from the base norm as1,8,100,1440,20160,230400,1555200, thenzero; certificate /tmp/foulkes-step-norm-targeted-check.json. The proof is the source derivation above, not this check.

## Scope

This step-norm identity is established classical representation theory and is not claimed novel. It verifies the exact input for the proposed SU2 Weyl-endpoint overlap calculation. It does not by itself validate the finite-difference summation or the full general Hall/decomposition target. No new source defect was found in these audited passages.

# General diagonal characteristic-matrix resolvent

Let W_gamma be a finite-dimensional rational GL_n(C) irreducible with dominant integral highest weight gamma=(gamma_0,...,gamma_(n-1)). Let v be a nonzero highest vector for the standard GL_(n-1) on rows1,...,n-1, of full Cartan weight alpha=(alpha_0,...,alpha_(n-1)). Put mu=(alpha_1,...,alpha_(n-1)), so gamma_(i-1)>=alpha_i>=gamma_i. Let E=(E_ij), acting on W_gamma tensor (C^n)^* as the self-adjoint characteristic matrix in the standard dual coordinate basis. Set beta_j=gamma_j+n-1-j and a_i=alpha_i+n-i.

As an identity of rational functions of T,

[(T-E)^(-1)]_00 v = [ product_(i=1)^(n-1)(T-a_i) / product_(j=0)^(n-1)(T-beta_j) ] v.

Furthermore

[(T-E)^(-1)]_10 v = [ product_(i=2)^(n-1)(T-a_i) / product_(j=0)^(n-1)(T-beta_j) ] E_10 v.

The empty product is1. These identities do not require E_10v nonzero. All scalar factors in the second expression are strictly positive for real T>beta_0.

## Proof, including absent channels

Write D=(C^n)^*=Ce_0^* directsum D_rest. Take the GL_(n-1)-highest multiplicity space A of type mu in W_gamma tensor D. It is invariant under E, since E commutes with the diagonal GL_n action. Decompose A=Ce directsum B orthogonally, with e=v tensor e_0^*. The first summand is one dimensional by multiplicity-free GL_n to GL_(n-1) branching. The 00 resolvent coefficient is scalar on the whole Levi irreducible by covariance and Schur's lemma, and equals the e,e diagonal resolvent entry on A.

The full dual-Pieri decomposition is W_gamma tensor D = directsum_j W_(gamma-e_j), omitting non-dominant summands. E acts on summand j by beta_j. Thus the determinant of T-E on A is the product of T-beta_j over precisely those j for which gamma-e_j contains the Levi type mu.

The compression of E to B is the Levi characteristic matrix (E_ij)_(i,j>0). Indeed B lies in W_gamma tensor D_rest, and the coordinate compression removes the row/column0 operators. The Levi summands of W_gamma contributing to B are exactly W_(mu+e_i), with i=1,...,n-1 and mu+e_i interlacing gamma. Tensoring such a summand with D_rest contains W_mu once. On this copy, the compressed Levi characteristic matrix has eigenvalue (alpha_i+1)+(n-1)-i=a_i. Therefore its characteristic polynomial is the product of T-a_i over the allowed i.

The ordinary diagonal inverse/cofactor identity for the finite numerical matrix E|A now gives the quotient of those two characteristic polynomials. No noncommutative determinant is being taken in this step.

To recover the complete products, pair full channel j=i-1 with compressed channel i. Full channel j<n-1 is absent exactly when alpha_(j+1)=gamma_j: lowering gamma_j otherwise preserves the interlacing and dominance inequalities. Compressed channel i is absent under the same equality: raising alpha_i otherwise preserves its dominance and interlacing. In that event a_i=beta_(i-1), so the absent factors cancel. The last full channel j=n-1 is always present in the rational dual-Pieri rule. In particular gamma_(n-1)=0 does not justify omitting gamma-e_(n-1): the tensor product with the dual is rational, not necessarily polynomial. This proves the full-product rational identity even on boundary branches.

For the offdiagonal identity, write w_i=[(T-E)^(-1)]_i0v and w_0=f_0(T)v. Covariance gives E_1j w_j=w_1 for every j>1, because E_1jv=0. The weight of w_1 is alpha+e_1-e_0, so E_11w_1=(alpha_1+1)w_1. The row1 equation (T-E)w=e_0v is consequently

(T-alpha_1-n+1)w_1=f_0(T)E_10v.

Cancel the i=1 scalar factor in the established rational identity. Finally a_i<=gamma_(i-1)+n-i=beta_(i-1)<=beta_0; all factors T-a_i and T-beta_j are positive for T>beta_0.

## Exact published formula and conventions

Isaac, Werry and Gould, *Characteristic identities for Lie (super)algebras*, arXiv:1412.6852v1, Section3.3, PDFpages6-7, first display on page7, gives the diagonal spectral-projector coefficient

C_(k,m+1)= product_(p!=k)(b_k-b_p)^(-1) product_(ell=1)^m(b_k-c_ell-1).

Here their matrix is explicitly A_ij=a_ij (Section2.1 PDFpage2), their unbarred projector is the one for the dual tensor characteristic matrix, b are full characteristic roots, and c are Levi characteristic roots. Their barred negative-transpose matrix has a different, unshifted formula and must not be substituted. Taking m=n-1, moving our row0 to their last position while retaining the order1,...,n-1 of the Levi, b_j=beta_j and c_i=alpha_i+(n-1)-i. Therefore c_i+1=a_i exactly. Partial fractions of the ratio above reproduce their projector coefficients.

Molev, *Gelfand–Tsetlin bases for classical Lie algebras*, Section2.4, printedpages19-20 (PDF21-22), Equations2.30-2.33 independently verifies that the characteristic matrix is E_ij on the dual tensor and has eigenvalues gamma_j+n-1-j. SourceURL https://arxiv.org/pdf/math/0211289 ; local /tmp/lts-next-problem-20261130/molev-gt.pdf.

The all-rank local lemma is established. It does not identify the prefix-Q inverse in rank>3 and does not by itself establish full Hall or a positive Foulkes rule.

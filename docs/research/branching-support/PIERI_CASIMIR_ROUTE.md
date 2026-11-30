# Candidate finite-dimensional route to the literal raising coefficient

Status: mathematical route support, not a compiled proof or new proof credit.
The full Foulkes problem is still unresolved. This concerns only the existing
all-rank BranchingRaisingCoefficient endpoint and preserves its literal ordered
Molev vectors. Every adapter and identity below must be proved before use.

Use one-based coordinates, distinguished final axis m, Levi r=m-1, F=E_1m.
Let V_gamma have the actual positive invariant form. On Std_m tensor V_gamma
let Omega=sum E_ab tensor E_ba. Casimir coupling and standard Pieri give its
eigenvalues beta_i=gamma_i+1-i on the gamma+epsilon_i channels.

IMPORTANT API LIMIT: the pinned TauCeti GeneralLinear/Pieri module supplies
DUAL-standard Pieri, not standard Pieri. A standard version needs a verified
adapter, for example the involutive Lie automorphism X -> -J transpose(X) J,
with J reversing coordinates. This takes an upper highest weight gamma to
-reverse(gamma), and the twisted standard representation to dual-standard.
The hypotheses, module transports and tensor identifications remain obligations.
The cached Casimir module supplies glCasimir_smul_of_isGlHighestWeightVector
and representation_glCasimir_apply. No new noncommutative Capelli determinant
is required by this proposed route.

Fix an interlacing Levi weight nu. In the Levi-highest weight-nu subspace of
Std_m tensor V_gamma put w0=e_m tensor v_nu for a unit highest v_nu.
The other channels are j in J={1<=j<=r : nu_j>gamma_(j+1)}, from
Std_r tensor V_(nu-epsilon_j). Internal Casimir coupling Omega_L has distinct
scalar eigenvalues alpha_j=nu_j-j on these channels. Choose unit u_j.
In this orthonormal basis (w0,u_j), Omega is a Hermitian arrowhead matrix:
internal diagonal alpha_j, off-diagonal f_j. Its full eigenvalues are beta_1
and beta_(j+1), j in J. For an absent j, alpha_j=beta_(j+1), so cancellation
removes exactly the missing channels; this is not an unjustified genericity
argument. The ordinary characteristic polynomial evaluated at alpha_i gives

 |f_i|^2 = - product_present_beta(alpha_i-beta) /
                 product_(j in J,j!=i)(alpha_i-alpha_j).

Interlacing gives beta_i>alpha_i>beta_(i+1) for a present i, hence f_i!=0.
For nu=(B+1,c_2,...), i=1 and mu=nu-epsilon_1=(B,c),
u_1=e_1 tensor v_mu is already highest and Omega*u_1=B*u_1+e_m tensor Fv_mu.
Thus, for any unit vector v_mu on the actual branching line,

 ||F v_mu||^2 = A_B/C_B,
 A_B=(gamma_1-B) product_(j=2..m)(B-gamma_j+j-1),
 C_B=product_(j=2..m-1)(B-c_j+j).

Index check: C_B is evaluated on the TARGET first coordinate B+1;
alpha_1=B and alpha_j=c_j-j give B-c_j+j. This is important when identifying
the scalar of the right Cartan factors in Z_1.

To recover the LITERAL lowering operators (not just a norm for arbitrary lines),
let x be the internal part of Omega*w0: x=sum e_j tensor y_j,
y_j=E_mj*v_nu. It is Levi-highest of weight nu. For any such highest tensor,
coefficient_i(Omega_L*x)=alpha_i*y_i+sum_(j>i) E_ji*y_j.
Indeed highestness gives E_ab*y_j=-delta_(j,a)*y_b for a<b, and the diagonal
weight of y_i is nu-epsilon_i. Let T be this upper-triangular block operator.
For fixed i put q_i(t)=product_(j>i)(t-alpha_j). Applying q_i(T) kills all
coordinates above i. Its ith coordinate is exactly the Molev path expression
Z_i*v_nu, with increasing path products
E_i1,i E_i2,i1 ... E_is,is-1 E_m,is and complementary scalar factors
product_(j>i not on path)(alpha_i-alpha_j).

One proof of the triangular polynomial identity: define the path row C_ij with
C_ii=product_(j>i)(alpha_i-alpha_j) and show by appending a final path node that
 (alpha_i-alpha_j) C_ij = sum_(k=i..j-1) C_ik E_jk.
This is the left-eigenrow relation. The ith row of q_i(T) satisfies the same
relation and diagonal value; uniqueness follows successively in j since the
scalar alpha differences are nonzero. All matrix entries are endomorphisms;
only the alpha scalars commute, and root products retain their exact order.

For a highest tensor in Std_r tensor V_(nu-epsilon_j), the largest nonzero
coefficient index is j: its largest coefficient is highest in the source
irreducible, so uniqueness of source highest weight forces that index to be j.
Expand x=sum f_j*u_j. In coefficient_i(q_i(Omega_L)*x), the j>i terms die by
q_i, the j<i terms have zero coefficient_i, leaving the nonzero term
q_i(alpha_i)*f_i*coefficient_i(u_i). Thus literal Z_i*v_nu is nonzero highest
of weight nu-epsilon_i whenever that branch interlaces. Apply these steps in
the exact descending-index order defining the article's xi_B; all intermediate
weights remain interlacing. This supplies nonzero literal xi_B and highestness.

Finally Z_1*xi_(B+1)=xi_B by the literal ordered definition. Adjointness kills
all nonempty-path terms in the pairing with xi_B, leaving C_B times E_m1.
If F*xi_B=t*xi_(B+1), with N_B=||xi_B||^2, this gives
N_B=C_B*conjugate(t)*N_(B+1). The intrinsic norm above gives
t*conjugate(t)*N_(B+1)=(A_B/C_B)*N_B. Multiply the first equality by t and
cancel the positive N_B to get t=A_B. At B=gamma_1, raising would give a highest
line outside the interlacing range, so F*xi_B=0 by actual branching.

This route requires substantial verified tensor/highest-space adapters and
ordinary finite-dimensional spectral/matrix arguments. It is a candidate for
native authors/coordinator to assess; source availability is not completion.

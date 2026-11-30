import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.RingTheory.Nilpotent.Exp
import TauCeti.RepresentationTheory.ClassicalGroups.Differential.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Transvection
import TauCeti.RepresentationTheory.ClassicalGroups.Weight.Differential
import TauCeti.RepresentationTheory.ClassicalGroups.Branching.Canonical
import TauCeti.RepresentationTheory.ClassicalGroups.Branching.ContravariantForm
import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.ContravariantForm
import TauCeti.RepresentationTheory.ClassicalGroups.GelfandTsetlin.Basis
import TauCeti.Algebra.Lie.Sl2.Classification
import TauCeti.Algebra.Lie.Sl2.CompleteReducibility
import FoulkesBranching.FiniteDimensionalSlTwoRepresentations
import FoulkesBranching.RisingFactorial

set_option maxHeartbeats 2000000

section

open TauCeti
open scoped BigOperators

private abbrev MomentSL := LieAlgebra.SpecialLinear.sl (Fin 2) ℂ

private theorem momentLower_pow (n i m : ℕ) :
    (Sl2Std.lower ℂ n ^ m) (Sl2Std.basisVector ℂ n i) =
      (↑((n - i).descFactorial m) : ℂ) • Sl2Std.basisVector ℂ n (i + m) := by
  have step (j : ℕ) : Sl2Std.lower ℂ n (Sl2Std.basisVector ℂ n j) =
      (↑(n - j) : ℂ) • Sl2Std.basisVector ℂ n (j + 1) := by
    rw [Sl2Std.lower_basisVector]
    by_cases h : j ≤ n
    · rw [Nat.cast_sub h]
    · rw [Sl2Std.basisVector_eq_zero (by omega : n < j + 1), smul_zero, smul_zero]
  induction m with
  | zero => simp
  | succ m ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, map_smul, step, smul_smul,
        Nat.descFactorial_succ, Nat.cast_mul]
      rw [show n - (i + m) = n - i - m by omega, mul_comm]
      rfl

private theorem momentRaise_pow (n i m : ℕ) (hi : i ≤ n) :
    ((-Sl2Std.raise ℂ n) ^ m) (Sl2Std.basisVector ℂ n i) =
      ((-1 : ℂ) ^ m * (↑(i.descFactorial m) : ℂ)) • Sl2Std.basisVector ℂ n (i - m) := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, map_smul, LinearMap.neg_apply,
        Sl2Std.raise_basisVector (by omega : i - m ≤ n), smul_neg, smul_smul, ← neg_smul,
        Nat.descFactorial_succ, Nat.cast_mul, pow_succ]
      rw [show i - m - 1 = i - (m + 1) by omega]
      congr 1
      ring

private theorem momentIntertwine_pow
    {M V : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup V] [Module ℂ V]
    (f : M →ₗ[ℂ] V) (A : Module.End ℂ M) (B : Module.End ℂ V)
    (h : ∀ x, f (A x) = B (f x)) (m : ℕ) (x : M) :
    f ((A ^ m) x) = (B ^ m) (f x) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, h, ih]

private theorem momentIntertwine_exp
    {M V : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup V] [Module ℂ V]
    (f : M →ₗ[ℂ] V) (A : Module.End ℂ M) (B : Module.End ℂ V)
    (h : ∀ x, f (A x) = B (f x)) (hA : IsNilpotent A) (hB : IsNilpotent B)
    (x : M) :
    let : Module ℚ (Module.End ℂ M) := Module.compHom _ (algebraMap ℚ ℂ)
    let : Module ℚ (Module.End ℂ V) := Module.compHom _ (algebraMap ℚ ℂ)
    f (IsNilpotent.exp A x) = IsNilpotent.exp B (f x) := by
  let : Module ℚ (Module.End ℂ M) := Module.compHom _ (algebraMap ℚ ℂ)
  let : Module ℚ (Module.End ℂ V) := Module.compHom _ (algebraMap ℚ ℂ)
  obtain ⟨a, ha⟩ := hA
  obtain ⟨b, hb⟩ := hB
  have hAm : A ^ (a + b) = 0 := by rw [pow_add, ha, zero_mul]
  have hBm : B ^ (a + b) = 0 := by rw [pow_add, hb, mul_zero]
  change f (IsNilpotent.exp A x) = IsNilpotent.exp B (f x)
  rw [IsNilpotent.exp_eq_sum hAm, IsNilpotent.exp_eq_sum hBm, LinearMap.sum_apply,
    LinearMap.sum_apply, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  change f ((algebraMap ℚ ℂ ((↑i.factorial : ℚ)⁻¹)) • (A ^ i) x) =
    (algebraMap ℚ ℂ ((↑i.factorial : ℚ)⁻¹)) • (B ^ i) (f x)
  rw [map_smul, momentIntertwine_pow f A B h]

private theorem momentRootActions
    {V : Type*} [AddCommGroup V] [Module ℂ V] [LieRingModule MomentSL V]
    [LieModule ℂ MomentSL V] {S : LieSubmodule ℂ MomentSL V} {n : ℕ}
    (e : Sl2Std ℂ n ≃ₗ⁅ℂ,MomentSL⁆ S) :
    let f := (S.incl.comp e.toLieModuleHom).toLinearMap
    (∀ x, f (Sl2Std.raise ℂ n x) = LieModule.toEnd ℂ MomentSL V (slFinTwoBasis ℂ 0) (f x)) ∧
    (∀ x, f (Sl2Std.lower ℂ n x) = LieModule.toEnd ℂ MomentSL V (slFinTwoBasis ℂ 1) (f x)) ∧
    (∀ x, f (Sl2Std.diag ℂ n x) = LieModule.toEnd ℂ MomentSL V (slFinTwoBasis ℂ 2) (f x)) := by
  let f := S.incl.comp e.toLieModuleHom
  refine ⟨fun x => ?_, fun x => ?_, fun x => ?_⟩
  · rw [← Sl2Std.lie_slFinTwoBasis_zero]
    exact f.map_lie _ _
  · rw [← Sl2Std.lie_slFinTwoBasis_one]
    exact f.map_lie _ _
  · rw [← Sl2Std.lie_slFinTwoBasis_two]
    exact f.map_lie _ _

private theorem momentNilpotentRoots
    (V : Type*) [AddCommGroup V] [Module ℂ V] [LieRingModule MomentSL V]
    [LieModule ℂ MomentSL V] [FiniteDimensional ℂ V] :
    IsNilpotent (LieModule.toEnd ℂ MomentSL V (slFinTwoBasis ℂ 0)) ∧
    IsNilpotent (LieModule.toEnd ℂ MomentSL V (slFinTwoBasis ℂ 1)) := by
  classical
  -- Alphabeta Math, Finite-dimensional representations of sl₂, step 1.1
  -- supplies the registered internal sum. The standard root powers give
  -- the degree bounds of steps 2.1 and 3.1 on each summand.
  obtain ⟨j, S, hS, hirr⟩ := (FiniteDimensionalSlTwoRepresentations V).1
  let E := LieModule.toEnd ℂ MomentSL V (slFinTwoBasis ℂ 0)
  let F := LieModule.toEnd ℂ MomentSL V (slFinTwoBasis ℂ 1)
  let m := Module.finrank ℂ V
  have hker (i : Fin j) :
      (S i).toSubmodule ≤ (E ^ m).ker ∧ (S i).toSubmodule ≤ (F ^ m).ker := by
    let := hirr i
    obtain ⟨n, ⟨e⟩⟩ := (Sl2Std.existsUnique_nonempty_lieModuleEquiv (K := ℂ) (S i)).exists
    let f := ((S i).incl.comp e.symm.toLieModuleHom).toLinearMap
    obtain ⟨hE, hF, _⟩ := momentRootActions e.symm
    have hf : Function.Injective f := fun x y h => e.symm.injective (Subtype.ext h)
    have hn : n + 1 ≤ m := by
      simpa only [Sl2Std.finrank_eq] using LinearMap.finrank_le_finrank_of_injective hf
    have he : Sl2Std.raise ℂ n ^ m = 0 := by
      rw [← Nat.add_sub_of_le hn, pow_add, Sl2Std.raise_pow_eq_zero, zero_mul]
    have hFzero : Sl2Std.lower ℂ n ^ m = 0 := by
      rw [← Nat.add_sub_of_le hn, pow_add, Sl2Std.lower_pow_eq_zero, zero_mul]
    constructor
    · intro v hv
      change (E ^ m) v = 0
      let x : S i := ⟨v, hv⟩
      have hx : f (e x) = v := congrArg Subtype.val (e.symm_apply_apply x)
      rw [← hx, ← momentIntertwine_pow f _ E hE, he, LinearMap.zero_apply, map_zero]
    · intro v hv
      change (F ^ m) v = 0
      let x : S i := ⟨v, hv⟩
      have hx : f (e x) = v := congrArg Subtype.val (e.symm_apply_apply x)
      rw [← hx, ← momentIntertwine_pow f _ F hF, hFzero, LinearMap.zero_apply, map_zero]
  refine ⟨⟨m, LinearMap.ker_eq_top.mp ?_⟩, ⟨m, LinearMap.ker_eq_top.mp ?_⟩⟩
  · exact top_unique (hS.submodule_iSup_eq_top ▸ iSup_le (fun i => (hker i).1))
  · exact top_unique (hS.submodule_iSup_eq_top ▸ iSup_le (fun i => (hker i).2))

private abbrev MomentPoly := MvPolynomial Bool ℂ
private noncomputable abbrev momentX : MomentPoly := MvPolynomial.X false
private noncomputable abbrev momentY : MomentPoly := MvPolynomial.X true

private noncomputable def momentMonomials (n : ℕ) : Sl2Std ℂ n →ₗ[ℂ] MomentPoly :=
  (Sl2Std.basis ℂ n).constr ℂ fun i => momentX ^ (n - i.val) * momentY ^ i.val

private theorem momentMonomials_basis (n : ℕ) (i : Fin (n + 1)) :
    momentMonomials n (Sl2Std.basis ℂ n i) = momentX ^ (n - i.val) * momentY ^ i.val :=
  (Sl2Std.basis ℂ n).constr_basis ℂ _ i

private theorem momentMonomials_vector (n i : ℕ) (hi : i ≤ n) :
    momentMonomials n (Sl2Std.basisVector ℂ n i) = momentX ^ (n - i) * momentY ^ i := by
  rw [Sl2Std.basisVector_eq_basis (Nat.lt_succ_of_le hi), momentMonomials_basis]

private theorem momentMonomials_injective (n : ℕ) : Function.Injective (momentMonomials n) := by
  let exponent (i : Fin (n + 1)) : Bool →₀ ℕ :=
    Finsupp.single false (n - i.val) + Finsupp.single true i.val
  have he : Function.Injective exponent := by
    intro i j h
    apply Fin.ext
    simpa [exponent] using congrFun (congrArg DFunLike.coe h) true
  let extract (i : Fin (n + 1)) : MomentPoly →ₗ[ℂ] ℂ := MvPolynomial.lcoeff ℂ (exponent i)
  have h (i : Fin (n + 1)) :
      (extract i).comp (momentMonomials n) = (Sl2Std.basis ℂ n).coord i := by
    apply (Sl2Std.basis ℂ n).ext
    intro j
    change extract i (momentMonomials n (Sl2Std.basis ℂ n j)) = _
    rw [momentMonomials_basis, Module.Basis.coord_apply, Module.Basis.repr_self]
    change (momentX ^ (n - j.val) * momentY ^ j.val).coeff (exponent i) = _
    rw [show momentX ^ (n - j.val) * momentY ^ j.val =
        MvPolynomial.monomial (exponent j) 1 by
      simp only [momentX, momentY, MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial,
        exponent, mul_one]]
    simp [MvPolynomial.coeff_monomial, he.eq_iff, Finsupp.single_apply]
  intro a b hab
  apply (Sl2Std.basis ℂ n).repr.injective
  ext i
  exact (LinearMap.congr_fun (h i) a).symm.trans
    ((congrArg (extract i) hab).trans (LinearMap.congr_fun (h i) b))

private theorem momentBinomialExp {M : Type*} [AddCommGroup M] [Module ℂ M]
    (f : M →ₗ[ℂ] MomentPoly) (A : Module.End ℂ M) (v : M)
    (d p : ℕ) (hd : p < d) (hA : A ^ d = 0)
    (x y z : MomentPoly)
    (hbody : ∀ m ≤ p, f ((A ^ m) v) =
      (↑(p.descFactorial m) : ℂ) • (x ^ m * y ^ (p - m) * z))
    (htail : ∀ m, p < m → f ((A ^ m) v) = 0) :
    let : Module ℚ (Module.End ℂ M) := Module.compHom _ (algebraMap ℚ ℂ)
    f (IsNilpotent.exp A v) = (x + y) ^ p * z := by
  let : Module ℚ (Module.End ℂ M) := Module.compHom _ (algebraMap ℚ ℂ)
  change f (IsNilpotent.exp A v) = _
  rw [IsNilpotent.exp_eq_sum hA, LinearMap.sum_apply, map_sum]
  have term (i : ℕ) : f (((↑i.factorial : ℚ)⁻¹ • A ^ i) v) =
      ((↑i.factorial : ℂ)⁻¹) • f ((A ^ i) v) := by
    change f ((algebraMap ℚ ℂ ((↑i.factorial : ℚ)⁻¹)) • (A ^ i) v) = _
    rw [map_smul, map_inv₀, map_natCast]
  simp only [term]
  rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt hd)) (fun i _ hi => by
    rw [htail i (by simpa using hi), smul_zero]), add_pow, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [hbody i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)), Nat.descFactorial_eq_factorial_mul_choose,
    Nat.cast_mul, smul_smul, ← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero i),
    one_mul, Algebra.smul_def, map_natCast]
  ring

private theorem momentMonomials_exp_lower (n : ℕ) :
    let : Module ℚ (Module.End ℂ (Sl2Std ℂ n)) := Module.compHom _ (algebraMap ℚ ℂ)
    ∀ v : Sl2Std ℂ n, momentMonomials n (IsNilpotent.exp (Sl2Std.lower ℂ n) v) =
      MvPolynomial.aeval (fun b : Bool => if b then momentY else momentX + momentY)
        (momentMonomials n v) := by
  let : Module ℚ (Module.End ℂ (Sl2Std ℂ n)) := Module.compHom _ (algebraMap ℚ ℂ)
  let sub : MomentPoly →ₐ[ℂ] MomentPoly :=
    MvPolynomial.aeval (fun b : Bool => if b then momentY else momentX + momentY)
  change ∀ v, (momentMonomials n).comp (IsNilpotent.exp (Sl2Std.lower ℂ n)) v =
    sub.toLinearMap.comp (momentMonomials n) v
  apply LinearMap.congr_fun
  apply (Sl2Std.basis ℂ n).ext
  intro i
  have hi : i.val ≤ n := Nat.le_of_lt_succ i.isLt
  change momentMonomials n (IsNilpotent.exp (Sl2Std.lower ℂ n) (Sl2Std.basis ℂ n i)) =
    sub (momentMonomials n (Sl2Std.basis ℂ n i))
  rw [momentMonomials_basis]
  have hx : sub momentX = momentX + momentY := MvPolynomial.aeval_X _ _
  have hy : sub momentY = momentY := MvPolynomial.aeval_X _ _
  rw [map_mul, map_pow, map_pow, hx, hy, add_comm momentX momentY]
  rw [← Sl2Std.basisVector_eq_basis i.isLt]
  apply momentBinomialExp _ _ _ (n + 1) (n - i.val) (by omega) Sl2Std.lower_pow_eq_zero
  · intro m hm
    rw [momentLower_pow, map_smul, momentMonomials_vector _ _ (by omega),
      show n - (i.val + m) = n - i.val - m by omega, pow_add]
    ring
  · intro m hm
    rw [momentLower_pow, Nat.descFactorial_eq_zero_iff_lt.mpr hm, Nat.cast_zero, zero_smul, map_zero]

private theorem momentMonomials_exp_neg_raise (n : ℕ) :
    let : Module ℚ (Module.End ℂ (Sl2Std ℂ n)) := Module.compHom _ (algebraMap ℚ ℂ)
    ∀ v : Sl2Std ℂ n, momentMonomials n (IsNilpotent.exp (-Sl2Std.raise ℂ n) v) =
      MvPolynomial.aeval (fun b : Bool => if b then momentY - momentX else momentX)
        (momentMonomials n v) := by
  let : Module ℚ (Module.End ℂ (Sl2Std ℂ n)) := Module.compHom _ (algebraMap ℚ ℂ)
  let sub : MomentPoly →ₐ[ℂ] MomentPoly :=
    MvPolynomial.aeval (fun b : Bool => if b then momentY - momentX else momentX)
  change ∀ v, (momentMonomials n).comp (IsNilpotent.exp (-Sl2Std.raise ℂ n)) v =
    sub.toLinearMap.comp (momentMonomials n) v
  apply LinearMap.congr_fun
  apply (Sl2Std.basis ℂ n).ext
  intro i
  have hi : i.val ≤ n := Nat.le_of_lt_succ i.isLt
  change momentMonomials n (IsNilpotent.exp (-Sl2Std.raise ℂ n) (Sl2Std.basis ℂ n i)) =
    sub (momentMonomials n (Sl2Std.basis ℂ n i))
  rw [momentMonomials_basis]
  have hx : sub momentX = momentX := MvPolynomial.aeval_X _ _
  have hy : sub momentY = momentY - momentX := MvPolynomial.aeval_X _ _
  rw [map_mul, map_pow, map_pow, hx, hy, mul_comm, sub_eq_add_neg, add_comm momentY]
  rw [← Sl2Std.basisVector_eq_basis i.isLt]
  have hpow : (-Sl2Std.raise ℂ n) ^ (n + 1) = 0 := by
    rw [neg_pow, Sl2Std.raise_pow_eq_zero, mul_zero]
  apply momentBinomialExp _ _ _ (n + 1) i.val i.isLt hpow
  · intro m hm
    rw [momentRaise_pow n i.val m hi, map_smul, momentMonomials_vector _ _ (by omega),
      show n - (i.val - m) = n - i.val + m by omega, pow_add, neg_pow]
    simp only [Algebra.smul_def, map_mul, map_pow, map_neg, map_one]
    ring
  · intro m hm
    rw [momentRaise_pow n i.val m hi, Nat.descFactorial_eq_zero_iff_lt.mpr hm, Nat.cast_zero,
      mul_zero, zero_smul, map_zero]

private theorem momentStandardWeyl (n : ℕ) (i : Fin (n + 1)) :
    let : Module ℚ (Module.End ℂ (Sl2Std ℂ n)) := Module.compHom _ (algebraMap ℚ ℂ)
    IsNilpotent.exp (Sl2Std.lower ℂ n)
        (IsNilpotent.exp (-Sl2Std.raise ℂ n)
          (IsNilpotent.exp (Sl2Std.lower ℂ n) (Sl2Std.basis ℂ n i))) =
      (-1 : ℂ) ^ i.val • Sl2Std.basis ℂ n i.rev := by
  let : Module ℚ (Module.End ℂ (Sl2Std ℂ n)) := Module.compHom _ (algebraMap ℚ ℂ)
  -- Xiao, A root-string moment proof of branching nonvanishing, pp. 1 and 3.
  -- The article uses exp(F) exp(-E) exp(F), the inverse of the word in
  -- TauCeti.Algebra.Lie.Sl2.Weyl.Standard at b2350004, whose import is
  -- absent in this closure. Compute the article's word by substitutions.
  -- Their composite sends X to Y and Y to -X.
  apply momentMonomials_injective n
  rw [momentMonomials_exp_lower, momentMonomials_exp_neg_raise, momentMonomials_exp_lower,
    map_smul, momentMonomials_basis, momentMonomials_basis]
  simp only [momentX, momentY, map_mul, map_pow, MvPolynomial.aeval_X, Bool.false_eq_true,
    ↓reduceIte, map_add, map_sub]
  have hi : i.val ≤ n := Nat.le_of_lt_succ i.isLt
  rw [show i.rev.val = n - i.val by simp [Fin.val_rev],
    show n - (n - i.val) = i.val by omega,
    show momentY - (momentX + momentY) = -momentX by ring,
    show momentX + momentY + -momentX = momentY by ring, neg_pow]
  simp only [Algebra.smul_def, map_pow, map_neg, map_one]
  ring

private theorem momentEF_basis (n j : ℕ) :
    Sl2Std.raise ℂ n (Sl2Std.lower ℂ n (Sl2Std.basisVector ℂ n j)) =
      (↑(n - j) * ↑(j + 1) : ℂ) • Sl2Std.basisVector ℂ n j := by
  have h := momentLower_pow n j 1
  rw [pow_one, Nat.descFactorial_one] at h
  rw [h, map_smul]
  by_cases hj : j < n
  · rw [Sl2Std.raise_basisVector (by omega : j + 1 ≤ n), smul_smul, Nat.add_sub_cancel]
  · rw [show n - j = 0 by omega, Nat.cast_zero, zero_mul, zero_smul, zero_smul]

private theorem momentInnerSelf {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (x : V) : Inner.inner ℂ x x = Complex.ofReal (‖x‖ ^ (2 : ℕ)) := by
  rw [Complex.ofReal_pow]
  exact inner_self_eq_norm_sq_to_K x

private theorem momentNorms {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {n : ℕ} (f : Sl2Std ℂ n →ₗ[ℂ] V) (E F : Module.End ℂ V)
    (hE : ∀ x, f (Sl2Std.raise ℂ n x) = E (f x))
    (hF : ∀ x, f (Sl2Std.lower ℂ n x) = F (f x))
    (hAdj : ∀ x y, Inner.inner ℂ (E x) y = Inner.inner ℂ x (F y))
    (i m : ℕ) :
    let u := f (Sl2Std.basisVector ℂ n i)
    ‖(F ^ m) u‖ ^ 2 =
      (↑((n - i).descFactorial m) : ℝ) * (↑((i + 1).ascFactorial m) : ℝ) * ‖u‖ ^ 2 := by
  let u := f (Sl2Std.basisVector ℂ n i)
  change ‖(F ^ m) u‖ ^ 2 = _
  -- Step 2.1 supplies the ladder pattern. Use the monomial normalization
  -- of the checked standard basis and the given Hermitian adjoint to
  -- turn its two ladder coefficients into a squared-norm recurrence.
  induction m with
  | zero => simp [u]
  | succ m ih =>
      let q := (F ^ m) u
      have hq : q = (↑((n - i).descFactorial m) : ℂ) • f (Sl2Std.basisVector ℂ n (i + m)) := by
        change (F ^ m) (f (Sl2Std.basisVector ℂ n i)) = _
        rw [← momentIntertwine_pow f _ F hF, momentLower_pow, map_smul]
      have hef : E (F q) = (↑(n - (i + m)) * ↑(i + m + 1) : ℂ) • q := by
        rw [hq, map_smul, map_smul, ← hF, ← hE, momentEF_basis, map_smul,
          smul_smul, smul_smul, mul_comm (↑((n - i).descFactorial m) : ℂ)]
      have hstep : ‖F q‖ ^ 2 = (↑(n - (i + m)) : ℝ) * (↑(i + m + 1) : ℝ) * ‖q‖ ^ 2 := by
        have h := (hAdj (F q) q).symm
        rw [hef, inner_smul_left, map_mul, Complex.conj_natCast, Complex.conj_natCast,
          momentInnerSelf, momentInnerSelf] at h
        apply Complex.ofReal_injective
        rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_natCast]
        exact h
      rw [show (F ^ (m + 1)) u = F q by rw [pow_succ', mul_apply_eq_comp]]
      change ‖F q‖ ^ 2 = _
      rw [hstep, show ‖q‖ ^ 2 = _ from ih, Nat.descFactorial_succ, Nat.ascFactorial_succ,
        Nat.cast_mul, Nat.cast_mul, show n - (i + m) = n - i - m by omega,
        show i + 1 + m = i + m + 1 by omega]
      ring

private theorem momentComponent {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [LieRingModule MomentSL V] [LieModule ℂ MomentSL V] [FiniteDimensional ℂ V]
    (k r : ℕ) {S : LieSubmodule ℂ MomentSL V}
    (e : Sl2Std ℂ (k + 2 * r) ≃ₗ⁅ℂ,MomentSL⁆ S) :
    let E := LieModule.toEnd ℂ MomentSL V (slFinTwoBasis ℂ 0)
    let F := LieModule.toEnd ℂ MomentSL V (slFinTwoBasis ℂ 1)
    let : Module ℚ (Module.End ℂ V) := Module.compHom _ (algebraMap ℚ ℂ)
    let W := IsNilpotent.exp F * IsNilpotent.exp (-E) * IsNilpotent.exp F
    let u : V := (e (Sl2Std.basis ℂ (k + 2 * r) ⟨r, by omega⟩) : S)
    (∀ x y, Inner.inner ℂ (E x) y = Inner.inner ℂ x (F y)) →
    (∀ ℓ : ℕ, ‖(F ^ ℓ) u‖ ^ 2 / ‖u‖ ^ 2 =
      (Nat.descFactorial (k + r) ℓ : ℝ) *
        Polynomial.eval ((r + 1 : ℕ) : ℝ) (RisingFactorial ℝ ℓ)) ∧
    Inner.inner ℂ (W u) ((F ^ k) u) / Complex.ofReal (‖u‖ ^ 2) =
      (-1 : ℂ) ^ r * ((Nat.factorial (k + r) : ℂ) / (Nat.factorial r : ℂ)) := by
  let n := k + 2 * r
  let f := (S.incl.comp e.toLieModuleHom).toLinearMap
  let E := LieModule.toEnd ℂ MomentSL V (slFinTwoBasis ℂ 0)
  let F := LieModule.toEnd ℂ MomentSL V (slFinTwoBasis ℂ 1)
  let : Module ℚ (Module.End ℂ V) := Module.compHom _ (algebraMap ℚ ℂ)
  let : Module ℚ (Module.End ℂ (Sl2Std ℂ n)) := Module.compHom _ (algebraMap ℚ ℂ)
  let W := IsNilpotent.exp F * IsNilpotent.exp (-E) * IsNilpotent.exp F
  let i : Fin (n + 1) := ⟨r, by dsimp [n]; omega⟩
  let u := f (Sl2Std.basis ℂ n i)
  change (∀ x y, Inner.inner ℂ (E x) y = Inner.inner ℂ x (F y)) →
    (∀ ℓ : ℕ, ‖(F ^ ℓ) u‖ ^ 2 / ‖u‖ ^ 2 = _) ∧
    Inner.inner ℂ (W u) ((F ^ k) u) / Complex.ofReal (‖u‖ ^ 2) = _
  intro hAdj
  obtain ⟨hE, hF, _⟩ := momentRootActions e
  have hu : u ≠ 0 := by
    intro h
    have hz : e (Sl2Std.basis ℂ n i) = 0 := Subtype.ext h
    exact (Sl2Std.basis ℂ n).ne_zero i (e.injective (hz.trans e.map_zero.symm))
  have huR : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hu)
  have norms (ℓ : ℕ) : ‖(F ^ ℓ) u‖ ^ 2 =
      (↑((k + r).descFactorial ℓ) : ℝ) * (↑((r + 1).ascFactorial ℓ) : ℝ) * ‖u‖ ^ 2 := by
    have h := momentNorms f E F hE hF hAdj r ℓ
    dsimp only at h
    rw [Sl2Std.basisVector_eq_basis i.isLt, show n - r = k + r by dsimp [n]; omega] at h
    exact h
  constructor
  · intro ℓ
    rw [RisingFactorial, ascPochhammer_nat_eq_natCast_ascFactorial, norms,
      mul_div_cancel_right₀ _ huR]
  · have hEn : ∀ x, f ((-Sl2Std.raise ℂ n) x) = (-E) (f x) := by
      intro x
      simp only [LinearMap.neg_apply, map_neg]
      exact congrArg Neg.neg (hE x)
    obtain ⟨nilE, nilF⟩ := momentNilpotentRoots V
    let w := f (Sl2Std.basis ℂ n i.rev)
    have hw : W u = (-1 : ℂ) ^ r • w := by
      dsimp only [W, u, w]
      simp only [mul_apply_eq_comp]
      rw [← momentIntertwine_exp f _ F hF Sl2Std.isNilpotent_lower nilF,
        ← momentIntertwine_exp f _ (-E) hEn Sl2Std.isNilpotent_raise.neg nilE.neg,
        ← momentIntertwine_exp f _ F hF Sl2Std.isNilpotent_lower nilF,
        momentStandardWeyl, map_smul]
    let a := (k + r).descFactorial k
    have hfactor : a = (r + 1).ascFactorial k := by
      dsimp [a]
      rw [Nat.add_comm k r, Nat.add_descFactorial_eq_ascFactorial]
    have ha : a ≠ 0 := by
      dsimp [a]
      intro hz
      have := Nat.descFactorial_eq_zero_iff_lt.mp hz
      omega
    have hfku : (F ^ k) u = (a : ℂ) • w := by
      change (F ^ k) (f (Sl2Std.basis ℂ n i)) = (a : ℂ) • w
      rw [← momentIntertwine_pow f _ F hF, ← Sl2Std.basisVector_eq_basis i.isLt,
        momentLower_pow, map_smul, show n - r = k + r by dsimp [n]; omega]
      have hi : i.rev.val = r + k := by simp [i, Fin.val_rev, n]; omega
      rw [← hi, Sl2Std.basisVector_eq_basis i.rev.isLt]
    -- At ℓ = k the two factorials agree, and the same nonzero lowering
    -- coefficient occurs squared in the norm of F^k u. Cancelling it
    -- identifies the norms of the two reflected monomials.
    have hnormw : ‖w‖ ^ 2 = ‖u‖ ^ 2 := by
      have h := norms k
      rw [← hfactor, hfku, norm_smul, Complex.norm_natCast, mul_pow, sq] at h
      exact mul_left_cancel₀ (mul_ne_zero (Nat.cast_ne_zero.mpr ha) (Nat.cast_ne_zero.mpr ha)) h
    have hfac : (a : ℂ) = (Nat.factorial (k + r) : ℂ) / (Nat.factorial r : ℂ) := by
      have hp := Nat.factorial_mul_descFactorial (n := k + r) (k := k) (by omega)
      rw [show k + r - k = r by omega] at hp
      apply (eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r))).mpr
      rw [mul_comm, ← Nat.cast_mul]
      exact_mod_cast hp
    rw [hw, hfku, inner_smul_left, inner_smul_right, map_pow, map_neg, map_one,
      momentInnerSelf, hnormw, ← mul_assoc,
      mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr huR), hfac]

/-- The component formulas depend on the Lie action and its Hermitian adjoints.
    This form is also usable when summing over invariant orthogonal complements. -/
theorem irreducibleSuTwoMomentsAndOverlapLie :
    ∀ (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℂ V]
      [LieRingModule MomentSL V] [LieModule ℂ MomentSL V] [FiniteDimensional ℂ V],
    let D := LieModule.toEnd ℂ MomentSL V
    let E := D (slFinTwoBasis ℂ 0)
    let F := D (slFinTwoBasis ℂ 1)
    let H := D (slFinTwoBasis ℂ 2)
    let : Module ℚ (Module.End ℂ V) := Module.compHom _ (algebraMap ℚ ℂ)
    let W := IsNilpotent.exp F * IsNilpotent.exp (-E) * IsNilpotent.exp F
    (∀ x y, Inner.inner ℂ (E x) y = Inner.inner ℂ x (F y)) →
    ∀ (S : LieSubmodule ℂ MomentSL V), LieModule.IsIrreducible ℂ MomentSL S →
      ∀ (k : ℕ) (v : S), v ≠ 0 → H (v : V) = (k : ℂ) • (v : V) →
        ∃ (r : ℕ) (e : Sl2Std ℂ (k + 2 * r) ≃ₗ⁅ℂ,MomentSL⁆ S) (c : ℂ),
          let u : V := (e (Sl2Std.basis ℂ (k + 2 * r) ⟨r, by omega⟩) : S)
          (v : V) = c • u ∧
          (∀ ℓ : ℕ, ‖(F ^ ℓ) u‖ ^ 2 / ‖u‖ ^ 2 =
            (Nat.descFactorial (k + r) ℓ : ℝ) *
              Polynomial.eval ((r + 1 : ℕ) : ℝ) (RisingFactorial ℝ ℓ)) ∧
          Inner.inner ℂ (W u) ((F ^ k) u) / Complex.ofReal (‖u‖ ^ 2) =
            (-1 : ℂ) ^ r * ((Nat.factorial (k + r) : ℂ) / (Nat.factorial r : ℂ)) := by
  intro V _ _ _ _ _ D E F H _ W hAdj S hirr k v hv hvH
  let := hirr
  -- Steps 1.2, 2.1 and 3.1. Use the standard-model classification over ℂ,
  -- where triangularizability is automatic. Its actual Lie equivalence
  -- also fixes the normalization needed for the two root actions.
  obtain ⟨n, ⟨e⟩⟩ := (Sl2Std.existsUnique_nonempty_lieModuleEquiv (K := ℂ) S).exists
  have hV : LieModule.toEnd ℂ MomentSL S (slFinTwoBasis ℂ 2) v = (k : ℂ) • v :=
    Subtype.ext hvH
  have hμ := Module.End.hasEigenvalue_of_hasEigenvector
    (show Module.End.HasEigenvector (LieModule.toEnd ℂ MomentSL S (slFinTwoBasis ℂ 2))
      (k : ℂ) v from ⟨Module.End.mem_eigenspace_iff.mpr hV, hv⟩)
  obtain ⟨⟨r, hr⟩, hkr⟩ := Sl2Std.exists_eq_sub_two_mul_of_hasEigenvalue e hμ
  change (k : ℂ) = (n : ℂ) - 2 * (r : ℂ) at hkr
  have hsum : (k : ℂ) + 2 * (r : ℂ) = (n : ℂ) := by
    rw [hkr]
    ring
  have hdegree : k + 2 * r = n := by exact_mod_cast hsum
  subst n
  have hd : Sl2Std.diag ℂ (k + 2 * r) (e v) = (k : ℂ) • e v := by
    rw [← Sl2Std.lie_slFinTwoBasis_two]
    calc
      _ = e (LieModule.toEnd ℂ MomentSL S (slFinTwoBasis ℂ 2) v) := (e.map_lie _ _).symm
      _ = _ := by rw [hV, map_smul]
  have hmem : e v ∈ ℂ ∙ Sl2Std.basis ℂ (k + 2 * r) ⟨r, hr⟩ := by
    rw [← Sl2Std.eigenspace_diag, ← hkr]
    exact Module.End.mem_eigenspace_iff.mpr hd
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
  refine ⟨r, e.symm, c, ?_, momentComponent k r e.symm hAdj⟩
  have h : v = c • e.symm (Sl2Std.basis ℂ (k + 2 * r) ⟨r, hr⟩) := by
    apply e.injective
    rw [map_smul, e.apply_symm_apply, hc]
  exact congrArg Subtype.val h

end

theorem IrreducibleSuTwoMomentsAndOverlap : (
let L := LieAlgebra.SpecialLinear.sl (Fin 2) Complex
let SU := Matrix.specialUnitaryGroup (Fin 2) Complex
∀ (V : Type*) [NormedAddCommGroup V] [InnerProductSpace Complex V]
  [LieRingModule L V] [LieModule Complex L V] [FiniteDimensional Complex V],
  let D := LieModule.toEnd Complex L V
  let E := D (TauCeti.slFinTwoBasis Complex 0)
  let F := D (TauCeti.slFinTwoBasis Complex 1)
  let H := D (TauCeti.slFinTwoBasis Complex 2)
  letI : Module Rat (Module.End Complex V) :=
    Module.compHom (Module.End Complex V) (algebraMap Rat Complex)
  let W : Module.End Complex V := IsNilpotent.exp F * IsNilpotent.exp (-E) * IsNilpotent.exp F
  ∀ (ρ : SU →* Module.End Complex V),
    (∀ (X : L) (g : Real → SU), g 0 = 1 →
      (∀ i j : Fin 2, HasDerivAt (fun t => (g t).val i j) (X.val i j) 0) →
      ∀ x : V, HasDerivAt (fun t => ρ (g t) x) (D X x) 0) →
    (∀ (g : SU) (x y : V),
      Inner.inner Complex (ρ g x) (ρ g y) = Inner.inner Complex x y) →
    (∀ x y : V, Inner.inner Complex (E x) y = Inner.inner Complex x (F y)) →
    ∀ (S : LieSubmodule Complex L V), LieModule.IsIrreducible Complex L S →
      ∀ (k : Nat) (v : S), v ≠ 0 → H (v : V) = (k : Complex) • (v : V) →
        ∃ (r : Nat) (e : LieModuleEquiv Complex L (TauCeti.Sl2Std Complex (k + 2 * r)) S)
          (c : Complex),
          let u : V := (e (TauCeti.Sl2Std.basis Complex (k + 2 * r)
            ⟨r, by omega⟩) : S)
          (v : V) = c • u ∧
          (∀ ℓ : Nat, ‖(F ^ ℓ) u‖ ^ 2 / ‖u‖ ^ 2 =
            (Nat.descFactorial (k + r) ℓ : Real) *
              Polynomial.eval ((r + 1 : Nat) : Real) (RisingFactorial Real ℓ)) ∧
          Inner.inner Complex (W u) ((F ^ k) u) / Complex.ofReal (‖u‖ ^ 2) =
            (-1 : Complex) ^ r * ((Nat.factorial (k + r) : Complex) / (Nat.factorial r : Complex))
) :=
(by
  intro L SU V _ _ _ _ _ D E F H W ρ _ _ hAdj
  -- On the specified irreducible Lie submodule the adjoint relation
  -- already gives the component formulas. The group action and its
  -- differential are supplied by the endpoint.
  exact irreducibleSuTwoMomentsAndOverlapLie V hAdj
)

#print axioms IrreducibleSuTwoMomentsAndOverlap

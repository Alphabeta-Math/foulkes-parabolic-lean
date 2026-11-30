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
import FoulkesBranching.IrreducibleSuTwoMomentsAndOverlap
import FoulkesBranching.IrreducibleSuTwoMomentPolynomial

set_option maxHeartbeats 2000000

open scoped BigOperators InnerProductSpace
open TauCeti

private abbrev SuTwoMomentSL := LieAlgebra.SpecialLinear.sl (Fin 2) ℂ

private theorem suTwoMomentShiftedDerivative (k m : ℕ) (hm : k ≤ m)
    (P : Polynomial ℂ) :
    Polynomial.eval (-1) (Polynomial.derivative^[k] (P * (1 + Polynomial.X) ^ m)) =
      if m = k then Polynomial.eval (-1) P * (k.factorial : ℂ) else 0 := by
  classical
  have hshift (j : ℕ) (hj : j ≤ k) :
      Polynomial.eval (-1) (Polynomial.derivative^[j] ((1 + Polynomial.X : Polynomial ℂ) ^ m)) =
        if m = j then (j.factorial : ℂ) else 0 := by
    rw [add_comm, ← Polynomial.C_1, Polynomial.iterate_derivative_X_add_pow]
    by_cases he : m = j
    · subst m
      simp [Nat.descFactorial_self]
    · have hpos : m - j ≠ 0 := by omega
      simp [he, hpos]
  rw [Polynomial.iterate_derivative_mul, Polynomial.eval_finsetSum]
  rw [Finset.sum_eq_single k]
  · simp only [Polynomial.eval_mul, Nat.choose_self, one_smul,
      Nat.sub_self, Function.iterate_zero_apply, hshift k le_rfl]
    split_ifs <;> simp
  · intro j hj hjk
    have hj' := Finset.mem_range.mp hj
    have hne : m ≠ j := by omega
    rw [Polynomial.eval_smul, Polynomial.eval_mul, hshift j (by omega), ite_eq_right hne,
      mul_zero, smul_zero]
  · simp

private theorem suTwoMomentPolynomialDerivative (k r : ℕ) :
    Polynomial.eval (-1) (Polynomial.derivative^[k]
      (∑ ℓ ∈ Finset.range (k + r + 1),
        Polynomial.C (((k + r).choose ℓ : ℂ) * ((r + ℓ).choose ℓ : ℂ)) *
          Polynomial.X ^ ℓ)) =
      (-1 : ℂ) ^ r * ((k + r).factorial : ℂ) / (r.factorial : ℂ) := by
  classical
  -- Lemma 2's shifted polynomial has a zero of order at least k in every
  -- summand at -1. Precisely the summand t = r has order k.
  rw [irreducibleSuTwoMomentPolynomial_eq, Polynomial.iterate_derivative_sum,
    Polynomial.eval_finsetSum, Finset.sum_eq_single r]
  · have hfac : ((k + r).choose r : ℂ) * (r.factorial : ℂ) * (k.factorial : ℂ) =
        ((k + r).factorial : ℂ) := by
      exact_mod_cast (show (k + r).choose r * r.factorial * k.factorial = (k + r).factorial by
        rw [← Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left r k),
          Nat.add_sub_cancel_right])
    rw [Nat.add_sub_cancel_right, suTwoMomentShiftedDerivative k k le_rfl, ite_eq_left rfl]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      Nat.choose_self, Nat.cast_one, mul_one]
    apply (eq_div_iff (by exact_mod_cast Nat.factorial_ne_zero r)).2
    rw [← hfac]
    ring
  · intro t ht htr
    have ht' := Finset.mem_range.mp ht
    rw [suTwoMomentShiftedDerivative k (k + r - t) (by omega), ite_eq_right (by omega)]
  · simp

private theorem suTwoMomentCoefficient (n r ℓ : ℕ) :
    (n.descFactorial ℓ : ℂ) * ((r + 1).ascFactorial ℓ : ℂ) / (ℓ.factorial : ℂ) ^ 2 =
      (n.choose ℓ : ℂ) * ((r + ℓ).choose ℓ : ℂ) := by
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.ascFactorial_eq_factorial_mul_choose]
  push_cast
  have hf : (ℓ.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero ℓ
  field_simp

section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

private theorem suTwoMomentInnerSelf (x : V) :
    Inner.inner ℂ x x = Complex.ofReal (‖x‖ ^ (2 : ℕ)) := by
  rw [Complex.ofReal_pow]
  exact inner_self_eq_norm_sq_to_K x

private noncomputable def suTwoMomentPoly (F : Module.End ℂ V) (m : ℕ) (v : V) :
    Polynomial ℂ :=
  ∑ ℓ ∈ Finset.range m,
    Polynomial.C (Complex.ofReal (‖(F ^ ℓ) v‖ ^ 2) / (ℓ.factorial : ℂ) ^ 2) *
      Polynomial.X ^ ℓ

private theorem suTwoMomentPoly_zero (F : Module.End ℂ V) (m : ℕ) :
    suTwoMomentPoly F m 0 = 0 := by
  simp [suTwoMomentPoly]

private theorem suTwoMomentPoly_smul (F : Module.End ℂ V) (m : ℕ) (c : ℂ) (u : V) :
    suTwoMomentPoly F m (c • u) = Polynomial.C ((starRingEnd ℂ) c * c) * suTwoMomentPoly F m u := by
  unfold suTwoMomentPoly
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ℓ _
  rw [map_smul, ← suTwoMomentInnerSelf, ← suTwoMomentInnerSelf, inner_smul_left, inner_smul_right,
    ← mul_assoc, mul_div_assoc, Polynomial.C_mul, mul_assoc]

private theorem suTwoMomentPoly_add (F : Module.End ℂ V) (m : ℕ) (u w : V)
    (horth : ∀ ℓ : ℕ, Inner.inner ℂ ((F ^ ℓ) u) ((F ^ ℓ) w) = 0) :
    suTwoMomentPoly F m (u + w) = suTwoMomentPoly F m u + suTwoMomentPoly F m w := by
  unfold suTwoMomentPoly
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro ℓ _
  have hnorm := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ (horth ℓ)
  simp only [← pow_two] at hnorm
  rw [map_add, hnorm, Complex.ofReal_add, add_div, map_add, add_mul]

private theorem suTwoMomentPowMem (S : Submodule ℂ V) (A : Module.End ℂ V)
    (hA : ∀ x ∈ S, A x ∈ S) (n : ℕ) {x : V} (hx : x ∈ S) :
    (A ^ n) x ∈ S := by
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp]
    exact hA _ ih

private theorem suTwoMomentExpMem (S : Submodule ℂ V) (A : Module.End ℂ V)
    (hA : ∀ x ∈ S, A x ∈ S) {x : V} (hx : x ∈ S) :
    letI : Module ℚ (Module.End ℂ V) := Module.compHom _ (algebraMap ℚ ℂ)
    IsNilpotent.exp A x ∈ S := by
  let : Module ℚ (Module.End ℂ V) := Module.compHom _ (algebraMap ℚ ℂ)
  -- The finite exponential is a linear combination of powers. This
  -- invariance uses its defining sum and does not need an exponent bound.
  unfold IsNilpotent.exp
  rw [LinearMap.sum_apply]
  apply S.sum_mem
  intro n _
  change ((algebraMap ℚ ℂ ((n.factorial : ℚ)⁻¹)) • ((A ^ n) x)) ∈ S
  exact S.smul_mem _ (suTwoMomentPowMem S A hA n hx)

variable [LieRingModule SuTwoMomentSL V] [LieModule ℂ SuTwoMomentSL V] [Module.Finite ℂ V]

private noncomputable abbrev suTwoMomentRoot (i : Fin 3) : Module.End ℂ V :=
  LieModule.toEnd ℂ SuTwoMomentSL V (slFinTwoBasis ℂ i)

local notation "E₂" => suTwoMomentRoot (V := V) 0
local notation "F₂" => suTwoMomentRoot (V := V) 1
local notation "H₂" => suTwoMomentRoot (V := V) 2
local notation "dV" => Module.finrank ℂ V

private noncomputable def suTwoMomentWeyl (V : Type*) [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [LieRingModule SuTwoMomentSL V] [LieModule ℂ SuTwoMomentSL V] :
    Module.End ℂ V :=
  letI : Module ℚ (Module.End ℂ V) := Module.compHom _ (algebraMap ℚ ℂ)
  let E := suTwoMomentRoot (V := V) 0
  let F := suTwoMomentRoot (V := V) 1
  IsNilpotent.exp F * IsNilpotent.exp (-E) * IsNilpotent.exp F

private theorem suTwoMomentIrreducible
    (hAdj : ∀ x y : V, Inner.inner ℂ (E₂ x) y = Inner.inner ℂ x (F₂ y))
    (S : LieSubmodule ℂ SuTwoMomentSL V) (hS : LieModule.IsIrreducible ℂ SuTwoMomentSL S)
    (k : ℕ) (v : S) (hvH : H₂ (v : V) = (k : ℂ) • (v : V)) :
    Inner.inner ℂ (suTwoMomentWeyl V (v : V)) ((F₂ ^ k) (v : V)) =
      Polynomial.eval (-1) (Polynomial.derivative^[k] (suTwoMomentPoly F₂ dV (v : V))) := by
  classical
  by_cases hv : v = 0
  · subst v
    change Inner.inner ℂ (suTwoMomentWeyl V 0) ((F₂ ^ k) 0) =
      Polynomial.eval (-1) (Polynomial.derivative^[k] (suTwoMomentPoly F₂ dV 0))
    simp [suTwoMomentPoly_zero]
  -- Alphabeta Math steps 2.1 and 3.1 give the irreducible weight string.
  -- Use the registered Lie/form version of the irreducible formulas
  -- in the ambient space so that all powers use the endpoint's operator.
  obtain ⟨r, e, c, hscale, hnorm, hoverlap⟩ :=
    irreducibleSuTwoMomentsAndOverlapLie V hAdj S hS k v hv hvH
  let i : Fin (k + 2 * r + 1) := ⟨r, by omega⟩
  let u : V := (e (Sl2Std.basis ℂ (k + 2 * r) i) : S)
  change (v : V) = c • u at hscale
  change ∀ ℓ : ℕ, ‖(F₂ ^ ℓ) u‖ ^ 2 / ‖u‖ ^ 2 =
    (Nat.descFactorial (k + r) ℓ : ℝ) *
      Polynomial.eval ((r + 1 : ℕ) : ℝ) (RisingFactorial ℝ ℓ) at hnorm
  change Inner.inner ℂ (suTwoMomentWeyl V u) ((F₂ ^ k) u) / Complex.ofReal (‖u‖ ^ 2) =
    (-1 : ℂ) ^ r * (((k + r).factorial : ℂ) / (r.factorial : ℂ)) at hoverlap
  have hu : u ≠ 0 := by
    intro he
    have hzero : e (Sl2Std.basis ℂ (k + 2 * r) i) = 0 := Subtype.ext he
    exact (Sl2Std.basis ℂ (k + 2 * r)).ne_zero i (e.injective (hzero.trans e.map_zero.symm))
  have hnorm_ne : ‖u‖ ^ (2 : ℕ) ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hu)
  have hcoef (ℓ : ℕ) :
      Complex.ofReal (‖(F₂ ^ ℓ) u‖ ^ 2) / (ℓ.factorial : ℂ) ^ 2 =
        Complex.ofReal (‖u‖ ^ 2) * (((k + r).choose ℓ : ℂ) * ((r + ℓ).choose ℓ : ℂ)) := by
    have hm := (div_eq_iff hnorm_ne).mp (hnorm ℓ)
    rw [show Polynomial.eval ((r + 1 : ℕ) : ℝ) (RisingFactorial ℝ ℓ) =
      ((r + 1).ascFactorial ℓ : ℝ) from ascPochhammer_nat_eq_natCast_ascFactorial ℝ _ _] at hm
    rw [hm, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_natCast,
      mul_comm _ (Complex.ofReal (‖u‖ ^ 2)), mul_div_assoc, suTwoMomentCoefficient]
  let f : Sl2Std ℂ (k + 2 * r) →ₗ[ℂ] V := S.toSubmodule.subtype.comp e.toLinearEquiv.toLinearMap
  have hd : k + 2 * r + 1 ≤ dV := by
    have hf : Function.Injective f := fun x y h => e.injective (Subtype.ext h)
    simpa only [Sl2Std.finrank_eq] using LinearMap.finrank_le_finrank_of_injective hf
  -- The normalized binomial coefficients vanish above k+r, so the
  -- shorter component sum agrees with the ambient finrank cutoff.
  have hpoly :
      suTwoMomentPoly F₂ dV u = Polynomial.C (Complex.ofReal (‖u‖ ^ 2)) *
        (∑ ℓ ∈ Finset.range (k + r + 1),
          Polynomial.C (((k + r).choose ℓ : ℂ) * ((r + ℓ).choose ℓ : ℂ)) *
            Polynomial.X ^ ℓ) := by
    unfold suTwoMomentPoly
    simp_rw [hcoef, Polynomial.C_mul, mul_assoc]
    rw [← Finset.mul_sum]
    congr 1
    symm
    refine Finset.sum_subset (Finset.range_mono (by omega)) ?_
    intro ℓ _ hℓ
    have hlt : k + r < ℓ := by
      simp only [Finset.mem_range] at hℓ
      omega
    simp [Nat.choose_eq_zero_of_lt hlt]
  rw [hscale, map_smul, map_smul, inner_smul_left, inner_smul_right,
    suTwoMomentPoly_smul, hpoly, Polynomial.iterate_derivative_C_mul,
    Polynomial.iterate_derivative_C_mul, Polynomial.eval_mul, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_C, suTwoMomentPolynomialDerivative]
  rw [(div_eq_iff (Complex.ofReal_ne_zero.mpr hnorm_ne)).mp hoverlap]
  ring

omit [Module.Finite ℂ V] in
private theorem suTwoMomentWeylMem (S : LieSubmodule ℂ SuTwoMomentSL V) {x : V}
    (hx : x ∈ S) : suTwoMomentWeyl V x ∈ S := by
  let : Module ℚ (Module.End ℂ V) := Module.compHom _ (algebraMap ℚ ℂ)
  change (IsNilpotent.exp F₂ * IsNilpotent.exp (-E₂) * IsNilpotent.exp F₂) x ∈ S
  rw [mul_apply_eq_comp, mul_apply_eq_comp]
  have hF : ∀ y ∈ S.toSubmodule, F₂ y ∈ S.toSubmodule := fun _ hy => S.lie_mem hy
  have hE : ∀ y ∈ S.toSubmodule, (-E₂) y ∈ S.toSubmodule :=
    fun y hy => by
      rw [LinearMap.neg_apply]
      exact S.toSubmodule.neg_mem (S.lie_mem (x := slFinTwoBasis ℂ 0) hy)
  exact suTwoMomentExpMem S.toSubmodule F₂ hF
    (suTwoMomentExpMem S.toSubmodule (-E₂) hE (suTwoMomentExpMem S.toSubmodule F₂ hF hx))

private noncomputable def suTwoMomentOrthogonal
    (hAdj : ∀ x y : V, Inner.inner ℂ (E₂ x) y = Inner.inner ℂ x (F₂ y))
    (S : LieSubmodule ℂ SuTwoMomentSL V) : LieSubmodule ℂ SuTwoMomentSL V := by
  -- Lemma 2 uses an orthogonal group decomposition. At Alphabeta Math
  -- step 1.1 the registered decomposition is algebraic. The adjoints
  -- make each successive orthogonal complement a Lie submodule.
  have hFAdj (x y : V) : Inner.inner ℂ (F₂ x) y = Inner.inner ℂ x (E₂ y) := by
    calc
      _ = (starRingEnd ℂ) (Inner.inner ℂ y (F₂ x)) := (inner_conj_symm _ _).symm
      _ = _ := by rw [← hAdj, inner_conj_symm]
  have hH : H₂ = E₂ * F₂ - F₂ * E₂ := by
    apply LinearMap.ext
    intro v
    change ⁅slFinTwoBasis ℂ 2, v⁆ =
      ⁅slFinTwoBasis ℂ 0, ⁅slFinTwoBasis ℂ 1, v⁆⁆ -
        ⁅slFinTwoBasis ℂ 1, ⁅slFinTwoBasis ℂ 0, v⁆⁆
    rw [← lie_slFinTwoBasis_zero_one, lie_lie]
  have hHAdj (x y : V) : Inner.inner ℂ (H₂ x) y = Inner.inner ℂ x (H₂ y) := by
    simp only [hH, LinearMap.sub_apply, mul_apply_eq_comp, inner_sub_left, inner_sub_right,
      hAdj, hFAdj]
  refine { S.toSubmoduleᗮ with lie_mem := ?_ }
  intro a x hx
  have hBasis (i : Fin 3) : suTwoMomentRoot (V := V) i x ∈ S.toSubmoduleᗮ := by
    apply (S.toSubmodule.mem_orthogonal _).2
    intro y hy
    fin_cases i
    · change Inner.inner ℂ y (E₂ x) = 0
      rw [← hFAdj]
      exact (S.toSubmodule.mem_orthogonal x).1 hx _ (S.lie_mem (x := slFinTwoBasis ℂ 1) hy)
    · change Inner.inner ℂ y (F₂ x) = 0
      rw [← hAdj]
      exact (S.toSubmodule.mem_orthogonal x).1 hx _ (S.lie_mem (x := slFinTwoBasis ℂ 0) hy)
    · change Inner.inner ℂ y (H₂ x) = 0
      rw [← hHAdj]
      exact (S.toSubmodule.mem_orthogonal x).1 hx _ (S.lie_mem (x := slFinTwoBasis ℂ 2) hy)
  change LieModule.toEnd ℂ SuTwoMomentSL V a x ∈ S.toSubmoduleᗮ
  rw [← (slFinTwoBasis ℂ).sum_repr a, map_sum, LinearMap.sum_apply]
  apply Submodule.sum_mem
  intro i _
  rw [map_smul, LinearMap.smul_apply]
  exact Submodule.smul_mem _ _ (hBasis i)

private theorem suTwoMomentExistsIrreducible
    (S : LieSubmodule ℂ SuTwoMomentSL V) (hS : S ≠ ⊥) :
    ∃ U : LieSubmodule ℂ SuTwoMomentSL V,
      U ≤ S ∧ U ≠ ⊥ ∧ LieModule.IsIrreducible ℂ SuTwoMomentSL U := by
  classical
  -- Alphabeta Math step 1.1 supplies an irreducible summand inside the
  -- current submodule. View it inside V via the Lie inclusion.
  obtain ⟨n, Q, hQ, hIrred⟩ := (FiniteDimensionalSlTwoRepresentations S).1
  have hn : 0 < n := by
    by_contra! hn
    have hn0 : n = 0 := by omega
    subst n
    have ht : (⊥ : Submodule ℂ S) = ⊤ := by simpa using hQ.submodule_iSup_eq_top
    apply hS
    apply LieSubmodule.toSubmodule_injective
    apply S.toSubmodule.eq_bot_iff.mpr
    intro x hx
    have hx' : (⟨x, hx⟩ : S) ∈ (⊥ : Submodule ℂ S) := ht.symm ▸ Submodule.mem_top
    exact congrArg Subtype.val ((Submodule.mem_bot ℂ).mp hx')
  let i : Fin n := ⟨0, hn⟩
  let U := (Q i).map S.incl
  have hU : U ≤ S := LieSubmodule.map_incl_le
  have hAtom := (TauCeti.isIrreducible_iff_isAtom (Q i)).1 (hIrred i)
  have hUAtom : IsAtom U := by
    constructor
    · intro hbot
      apply hAtom.1
      apply (LieSubmodule.map_injective_of_injective S.injective_incl)
      simpa [U] using hbot
    · intro P hP
      have hPS := hP.le.trans hU
      let P' := P.comap S.incl
      have hImg : P'.map S.incl = P := by
        ext y
        constructor
        · rintro ⟨z, hz, rfl⟩
          exact hz
        · intro hy
          exact ⟨⟨y, hPS hy⟩, hy, rfl⟩
      have hP' : P' < Q i := by
        apply (LieSubmodule.mapOrderEmbedding S.injective_incl).lt_iff_lt.mp
        change P'.map S.incl < U
        rwa [hImg]
      rw [← hImg, hAtom.2 P' hP', LieSubmodule.map_bot]
  exact ⟨U, hU, hUAtom.1, (TauCeti.isIrreducible_iff_isAtom U).2 hUAtom⟩

/-- The Lie algebra and inner product form of Lemma 2, for restriction to
the root subalgebra in the branching argument. -/
theorem suTwoMomentIdentityLie
    (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [LieRingModule SuTwoMomentSL V] [LieModule ℂ SuTwoMomentSL V] [Module.Finite ℂ V] :
    let D := LieModule.toEnd ℂ SuTwoMomentSL V
    let E := D (slFinTwoBasis ℂ 0)
    let F := D (slFinTwoBasis ℂ 1)
    let H := D (slFinTwoBasis ℂ 2)
    letI : Module ℚ (Module.End ℂ V) := Module.compHom _ (algebraMap ℚ ℂ)
    let W := IsNilpotent.exp F * IsNilpotent.exp (-E) * IsNilpotent.exp F
    (∀ x y : V, Inner.inner ℂ (E x) y = Inner.inner ℂ x (F y)) →
    ∀ (k : ℕ) (v : V), H v = (k : ℂ) • v →
      Inner.inner ℂ (W v) ((F ^ k) v) =
        Polynomial.eval (-1) (Polynomial.derivative^[k]
          (∑ ℓ ∈ Finset.range (Module.finrank ℂ V),
            Polynomial.C (Complex.ofReal (‖(F ^ ℓ) v‖ ^ 2) / (ℓ.factorial : ℂ) ^ 2) *
              Polynomial.X ^ ℓ)) := by
  classical
  intro D E F H W hAdj k v hv
  suffices hAll : ∀ S : LieSubmodule ℂ SuTwoMomentSL V, ∀ x ∈ S,
      H x = (k : ℂ) • x →
        Inner.inner ℂ (suTwoMomentWeyl V x) ((F ^ k) x) =
          Polynomial.eval (-1) (Polynomial.derivative^[k]
            (suTwoMomentPoly F (Module.finrank ℂ V) x)) from
    hAll ⊤ v (LieSubmodule.mem_top v) hv
  -- Recursing on the complement keeps both the Weyl word and the moment
  -- cutoff in V. Weight and orthogonality are checked at each split.
  intro S
  induction S using WellFoundedLT.induction with
  | ind S ih =>
    intro x hx hxH
    by_cases hS : S = ⊥
    · have hx0 : x = 0 := by
        subst S
        exact (LieSubmodule.mem_bot x).mp hx
      subst x
      simp [suTwoMomentPoly_zero]
    obtain ⟨U, hUS, hU0, hUirr⟩ := suTwoMomentExistsIrreducible S hS
    let O := suTwoMomentOrthogonal hAdj U
    let T := S ⊓ O
    have hcompl : IsCompl U.toSubmodule O.toSubmodule := U.toSubmodule.isCompl_orthogonal
    have hT : T < S := by
      refine lt_of_le_of_ne inf_le_left (fun he => hU0 ?_)
      apply LieSubmodule.toSubmodule_injective
      have hSO : S ≤ O := he ▸ (show T ≤ O from inf_le_right)
      exact hcompl.disjoint.eq_bot_of_le (show U.toSubmodule ≤ O.toSubmodule from hUS.trans hSO)
    obtain ⟨u, hu, w, hw, huw⟩ := Submodule.mem_sup.mp
      (show x ∈ U.toSubmodule ⊔ O.toSubmodule from hcompl.sup_eq_top ▸ Submodule.mem_top)
    have hwS : w ∈ S := by
      have h : u + w - u ∈ S := S.toSubmodule.sub_mem (huw ▸ hx) (hUS hu)
      simpa only [add_sub_cancel_left] using h
    have hHu : H u ∈ U := U.lie_mem (x := slFinTwoBasis ℂ 2) hu
    have hHw : H w ∈ O := O.lie_mem (x := slFinTwoBasis ℂ 2) hw
    have hab : (H u - (k : ℂ) • u) + (H w - (k : ℂ) • w) = 0 := by
      rw [sub_add_sub_comm, ← map_add, ← smul_add, huw, hxH, sub_self]
    have hneg : H u - (k : ℂ) • u = -(H w - (k : ℂ) • w) := by
      calc
        _ = (H u - (k : ℂ) • u + (H w - (k : ℂ) • w)) - (H w - (k : ℂ) • w) := by
          rw [add_sub_cancel_right]
        _ = _ := by rw [hab, zero_sub]
    have hu0 : H u - (k : ℂ) • u = 0 := by
      apply (Submodule.disjoint_def.mp hcompl.disjoint)
      · exact U.toSubmodule.sub_mem hHu (U.toSubmodule.smul_mem _ hu)
      · rw [hneg]
        exact O.toSubmodule.neg_mem (O.toSubmodule.sub_mem hHw (O.toSubmodule.smul_mem _ hw))
    have hw0 : H w - (k : ℂ) • w = 0 := by rwa [hu0, zero_add] at hab
    have hFu (ℓ : ℕ) : (F ^ ℓ) u ∈ U.toSubmodule :=
      suTwoMomentPowMem _ F (fun _ h => U.lie_mem (x := slFinTwoBasis ℂ 1) h) ℓ hu
    have hFw (ℓ : ℕ) : (F ^ ℓ) w ∈ O.toSubmodule :=
      suTwoMomentPowMem _ F (fun _ h => O.lie_mem (x := slFinTwoBasis ℂ 1) h) ℓ hw
    have horth (ℓ : ℕ) : Inner.inner ℂ ((F ^ ℓ) u) ((F ^ ℓ) w) = 0 :=
      (U.toSubmodule.mem_orthogonal _).1 (hFw ℓ) _ (hFu ℓ)
    have hc₁ : Inner.inner ℂ (suTwoMomentWeyl V u) ((F ^ k) w) = 0 :=
      (U.toSubmodule.mem_orthogonal _).1 (hFw k) _ (suTwoMomentWeylMem U hu)
    have hc₂ : Inner.inner ℂ (suTwoMomentWeyl V w) ((F ^ k) u) = 0 :=
      (U.toSubmodule.mem_orthogonal' _).1 (suTwoMomentWeylMem O hw) _ (hFu k)
    have hMu := suTwoMomentIrreducible hAdj U hUirr k ⟨u, hu⟩ (sub_eq_zero.mp hu0)
    have hMw := ih T hT w (show w ∈ S ⊓ O from ⟨hwS, hw⟩) (sub_eq_zero.mp hw0)
    have hadd (P Q : Polynomial ℂ) :
        Polynomial.derivative^[k] (P + Q) =
          Polynomial.derivative^[k] P + Polynomial.derivative^[k] Q := by
      simpa only [pow_apply_eq_iterate] using
        (map_add ((Polynomial.derivative : Module.End ℂ (Polynomial ℂ)) ^ k) P Q)
    rw [← huw, map_add, map_add, inner_add_left, inner_add_right, inner_add_right, hc₁, hc₂,
      add_zero, zero_add, suTwoMomentPoly_add _ _ _ _ horth, hadd, Polynomial.eval_add]
    exact congrArg₂ (· + ·) hMu hMw

end

theorem SuTwoMomentIdentity : (
let L := LieAlgebra.SpecialLinear.sl (Fin 2) Complex
let SU := Matrix.specialUnitaryGroup (Fin 2) Complex
∀ (V : Type*) [NormedAddCommGroup V] [InnerProductSpace Complex V]
  [LieRingModule L V] [LieModule Complex L V] [Module.Finite Complex V],
  let D := LieModule.toEnd Complex L V
  let E := D (TauCeti.slFinTwoBasis Complex 0)
  let F := D (TauCeti.slFinTwoBasis Complex 1)
  let H := D (TauCeti.slFinTwoBasis Complex 2)
  letI : Module Rat (Module.End Complex V) :=
    Module.compHom (Module.End Complex V) (algebraMap Rat Complex)
  let W : Module.End Complex V :=
    IsNilpotent.exp F * IsNilpotent.exp (-E) * IsNilpotent.exp F
  ∀ (ρ : Representation Complex SU V),
    (∀ (A : L) (g : Real → SU), g 0 = 1 →
      (∀ i j : Fin 2, HasDerivAt (fun t => (g t).val i j) (A.val i j) 0) →
      ∀ x : V, HasDerivAt (fun t => ρ (g t) x) (D A x) 0) →
    (∀ (g : SU) (x y : V), Inner.inner Complex (ρ g x) (ρ g y) = Inner.inner Complex x y) →
    (∀ x y : V, Inner.inner Complex (E x) y = Inner.inner Complex x (F y)) →
    ∀ (k : Nat) (v : V), H v = (k : Complex) • v →
    let G : Polynomial Complex :=
      Finset.sum (Finset.range (Module.finrank Complex V)) (fun ℓ =>
        Polynomial.C ((Complex.ofReal (‖(F ^ ℓ) v‖ ^ 2)) / (Nat.factorial ℓ : Complex) ^ 2) *
          Polynomial.X ^ ℓ)
    Inner.inner Complex (W v) ((F ^ k) v) =
      Polynomial.eval (-1) (Nat.iterate Polynomial.derivative k G)
) :=
(by
  intro L SU V _ _ _ _ _ D E F H W _ρ _hDerivative _hUnitary hAdj k v hv
  -- The Lie/form proof of Lemma 2 needs the adjoint relation. The group
  -- and differentiation hypotheses are retained in the article statement.
  exact suTwoMomentIdentityLie V hAdj k v hv)

#print axioms SuTwoMomentIdentity
#print axioms suTwoMomentIdentityLie

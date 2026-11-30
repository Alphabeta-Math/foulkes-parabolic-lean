import TauCeti.RepresentationTheory.ClassicalGroups.Differential.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Transvection
import TauCeti.RepresentationTheory.ClassicalGroups.Weight.Differential
import TauCeti.RepresentationTheory.ClassicalGroups.Branching.Canonical
import TauCeti.RepresentationTheory.ClassicalGroups.Branching.ContravariantForm
import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.ContravariantForm
import TauCeti.RepresentationTheory.ClassicalGroups.GelfandTsetlin.Basis
import TauCeti.Algebra.Lie.Sl2.Classification
import TauCeti.Algebra.Lie.Sl2.CompleteReducibility
import FoulkesBranching.VandermondeIdentity

set_option maxHeartbeats 2000000

/-- The coefficient identity in the proof of Lemma 2, with the dependence
on the representation confined to the article theorem's wrapper. -/
theorem irreducibleSuTwoMomentPolynomial_eq (k r : Nat) :
    (∑ ℓ ∈ Finset.range (k + r + 1),
      Polynomial.C (((k + r).choose ℓ : Complex) * ((r + ℓ).choose ℓ : Complex)) *
        Polynomial.X ^ ℓ) =
    ∑ t ∈ Finset.range (r + 1),
      Polynomial.C (((k + r).choose t : Complex) * (r.choose t : Complex)) *
        Polynomial.X ^ t * (1 + Polynomial.X) ^ (k + r - t) := by
  let n := k + r
  change (∑ ℓ ∈ Finset.range (n + 1), _) = ∑ t ∈ Finset.range (r + 1), _
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro ℓ
  simp only [Polynomial.finsetSum_coeff]
  -- Compare all coefficients as in Lemma 2. Beyond n the left coefficient
  -- vanishes by choose_eq_zero_of_lt.
  have leftCoeff :
      (∑ i ∈ Finset.range (n + 1),
        (Polynomial.C ((n.choose i : Complex) * ((r + i).choose i : Complex)) *
          Polynomial.X ^ i).coeff ℓ) =
      (n.choose ℓ : Complex) * ((r + ℓ).choose ℓ : Complex) := by
    simp only [Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single ℓ]
    · rw [ite_eq_left rfl]
    · intro i _ hi
      rw [ite_eq_right (Ne.symm hi)]
    · intro h
      have hn : n < ℓ := by simpa only [Finset.mem_range, Nat.lt_succ_iff, not_le] using h
      simp [Nat.choose_eq_zero_of_lt hn]
  have rightCoeff (t : Nat) :
      (Polynomial.C ((n.choose t : Complex) * (r.choose t : Complex)) *
        Polynomial.X ^ t * (1 + Polynomial.X) ^ (n - t)).coeff ℓ =
      (n.choose ℓ : Complex) * ((r.choose t : Complex) * (ℓ.choose t : Complex)) := by
    rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
    by_cases ht : t ≤ ℓ
    · rw [ite_eq_left ht, Polynomial.coeff_one_add_X_pow]
      -- choose_mul applies under t ≤ ℓ even for ℓ > n, when choose(n,ℓ)
      -- vanishes. This handles those degrees without a separate degree bound.
      have hchoose :
          (n.choose t : Complex) * ((n - t).choose (ℓ - t) : Complex) =
            (n.choose ℓ : Complex) * (ℓ.choose t : Complex) := by
        simpa only [Nat.cast_mul] using
          congrArg (fun a : Nat => (a : Complex)) (Nat.choose_mul (n := n) ht).symm
      calc
        _ = ((n.choose t : Complex) * ((n - t).choose (ℓ - t) : Complex)) *
              (r.choose t : Complex) := by ac_rfl
        _ = _ := by
          rw [hchoose]
          ac_rfl
    · simp [ht, Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge ht)]
  -- Alphabeta Math's Vandermonde steps 1.1–3.1 count and sum the blocks.
  -- Apply the registered VandermondeIdentity at (r, ℓ, ℓ). Step 4.1's
  -- vanishing argument lets us compare the two ranges on their intersection.
  -- On t ≤ ℓ, choose_symm turns the second index ℓ - t into t.
  let term (t : Nat) := (r.choose t : Complex) * (ℓ.choose t : Complex)
  have reindex :
      ∑ t ∈ Finset.range (r + 1), term t = ∑ t ∈ Finset.range (ℓ + 1), term t := by
    let common := Finset.range (r + 1) ∩ Finset.range (ℓ + 1)
    have hr : ∑ t ∈ common, term t = ∑ t ∈ Finset.range (r + 1), term t := by
      refine Finset.sum_subset Finset.inter_subset_left (fun t ht hcommon => ?_)
      have hℓ : ℓ < t := by
        apply Nat.lt_of_not_ge
        intro htℓ
        exact hcommon (Finset.mem_inter.mpr ⟨ht, Finset.mem_range.mpr (Nat.lt_succ_of_le htℓ)⟩)
      simp [term, Nat.choose_eq_zero_of_lt hℓ]
    have hℓ : ∑ t ∈ common, term t = ∑ t ∈ Finset.range (ℓ + 1), term t := by
      refine Finset.sum_subset Finset.inter_subset_right (fun t ht hcommon => ?_)
      have hr : r < t := by
        apply Nat.lt_of_not_ge
        intro htr
        exact hcommon (Finset.mem_inter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le htr), ht⟩)
      simp [term, Nat.choose_eq_zero_of_lt hr]
    exact hr.symm.trans hℓ
  have convolution :
      ((r + ℓ).choose ℓ : Complex) = ∑ t ∈ Finset.range (ℓ + 1), term t := by
    have hv := congrArg (fun a : Nat => (a : Complex)) (VandermondeIdentity r ℓ ℓ)
    simp only [Nat.cast_sum, Nat.cast_mul] at hv
    refine hv.trans (Finset.sum_congr rfl (fun t ht => ?_))
    have ht' : t ≤ ℓ := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
    simp only [term, Nat.choose_symm ht']
  rw [leftCoeff, convolution, ← reindex, Finset.mul_sum]
  exact Finset.sum_congr rfl fun t _ => (rightCoeff t).symm

theorem IrreducibleSuTwoMomentPolynomial : (let L := LieAlgebra.SpecialLinear.sl (Fin 2) Complex
let SU := Matrix.specialUnitaryGroup (Fin 2) Complex
let toGL : SU →* Matrix.GeneralLinearGroup (Fin 2) Complex :=
  Unitary.toUnits.comp (Submonoid.inclusion Matrix.specialUnitaryGroup_le_unitaryGroup)
∀ (V : Type*) [NormedAddCommGroup V] [NormedSpace Complex V]
  [Module.Finite Complex V] [LieRingModule L V] [LieModule Complex L V]
  (ρ : Representation Complex SU V),
  letI : NormedSpace Real V := NormedSpace.restrictScalars Real Complex V
  let D := LieModule.toEnd Complex L V
  (∀ (A : L), Matrix.conjTranspose (A : Matrix (Fin 2) (Fin 2) Complex) =
      -(A : Matrix (Fin 2) (Fin 2) Complex) →
    ∀ (g : Real → SU),
      (∀ t : Real, (g t : Matrix (Fin 2) (Fin 2) Complex) =
        NormedSpace.exp ((t : Complex) • (A : Matrix (Fin 2) (Fin 2) Complex))) →
      ∀ x : V, HasDerivAt (fun t : Real => ρ (g t) x) (D A x) 0) →
  let E := D (LieAlgebra.SpecialLinear.single (0 : Fin 2) 1 Fin.zero_ne_one 1)
  let F := D (LieAlgebra.SpecialLinear.single (1 : Fin 2) 0 (Ne.symm Fin.zero_ne_one) 1)
  let H := D (LieAlgebra.SpecialLinear.singleSubSingle (0 : Fin 2) 1 1)
  ∀ (B : V →ₛₗ[starRingEnd Complex] V →ₗ[Complex] Complex),
    (∀ x y : V, B y x = star (B x y)) →
    (∀ x : V, x ≠ 0 → 0 < Complex.re (B x x)) →
    (∀ (g : SU) (x y : V), B (ρ g x) (ρ g y) = B x y) →
    (∀ x y : V, B (E x) y = B x (F y)) →
    ∀ (k : Nat) (v : V), H v = (k : Complex) • v →
    ∀ (r : Nat),
      let d := k + 2 * r
      let σ := (TauCeti.symPowerRep Complex 2 d).comp toGL
      let u := SymmetricPower.tprod Complex (fun i : Fin d =>
        Pi.basisFun Complex (Fin 2) (if i.val < k + r then 0 else 1))
      ∀ (ι : Representation.IntertwiningMap σ ρ), Function.Injective ι →
      ∀ (a : Complex),
        (∀ y : SymmetricPower Complex (Fin d) (Fin 2 → Complex),
          B (v - a • ι u) (ι y) = 0) →
        let z : Polynomial Complex := Polynomial.X
        let normalizedMomentPolynomial :=
          Finset.sum (Finset.range (k + r + 1)) (fun ℓ =>
            Polynomial.C (((Nat.choose (k + r) ℓ : Complex) *
              (Nat.choose (r + ℓ) ℓ : Complex))) * z ^ ℓ)
        normalizedMomentPolynomial =
          Finset.sum (Finset.range (r + 1)) (fun t =>
            Polynomial.C (((Nat.choose (k + r) t : Complex) *
              (Nat.choose r t : Complex))) * z ^ t * (1 + z) ^ (k + r - t))) :=
(by
  -- The reviewed component hypotheses fix the meaning of the moment
  -- polynomial. After its coefficients are specified, the identity is
  -- the coefficient comparison in Lemma 2 and depends only on k and r.
  intro L SU toGL V _ _ _ _ _ ρ D _ E F H B _ _ _ _ k v _ r d σ u ι _ a _ z normalizedMomentPolynomial
  exact irreducibleSuTwoMomentPolynomial_eq k r)

#print axioms VandermondeIdentity
#print axioms irreducibleSuTwoMomentPolynomial_eq
#print axioms IrreducibleSuTwoMomentPolynomial

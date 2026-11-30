import TauCeti.RepresentationTheory.ClassicalGroups.Differential.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Transvection
import TauCeti.RepresentationTheory.ClassicalGroups.Weight.Differential
import TauCeti.RepresentationTheory.ClassicalGroups.Branching.Canonical
import TauCeti.RepresentationTheory.ClassicalGroups.Branching.ContravariantForm
import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.ContravariantForm
import TauCeti.RepresentationTheory.ClassicalGroups.GelfandTsetlin.Basis
import TauCeti.Algebra.Lie.Sl2.Classification
import TauCeti.Algebra.Lie.Sl2.CompleteReducibility
import FoulkesBranching.SuTwoMomentIdentity
import FoulkesBranching.BranchingMomentDerivative
import FoulkesBranching.RisingFactorialRatioPolynomial
import FoulkesBranching.PolynomialFiniteDifferenceIdentity
import FoulkesBranching.RootStringNormMoments
section
open scoped BigOperators InnerProductSpace

-- Xiao's SU(2) moment lemma, between (4) and (5), is applied in the actual
-- GL module. The compiled Lie/inner-product proof builds orthogonal
-- complements using E*=F, so the SU(2) curve hypotheses are unnecessary here.
private theorem initialOverlap_moment
    {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    (D : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ →ₗ⁅ℂ⁆ Module.End ℂ V)
    (B : V →ₛₗ[starRingEnd ℂ] V →ₗ[ℂ] ℂ)
    (hsym : ∀ x y, B y x = star (B x y))
    (hpos : ∀ x, x ≠ 0 → 0 < (B x x).re)
    (P K : ℕ) (w : V) :
    let E := D (Matrix.single 0 1 1)
    let F := D (Matrix.single 1 0 1)
    let H := D (Matrix.single 0 0 1) - D (Matrix.single 1 1 1)
    letI : Module ℚ (Module.End ℂ V) := Module.compHom _ (algebraMap ℚ ℂ)
    let W := IsNilpotent.exp F * IsNilpotent.exp (-E) * IsNilpotent.exp F
    (∀ x y, B (E x) y = B x (F y)) →
    H w = (K : ℂ) • w →
    (F ^ (P + 1)) w = 0 →
    B (W w) ((F ^ K) w) =
      Polynomial.eval (-1) (Polynomial.derivative^[K]
        (∑ ℓ ∈ Finset.range (P + 1),
          Polynomial.C (Complex.ofReal (B ((F ^ ℓ) w) ((F ^ ℓ) w)).re /
            (ℓ.factorial : ℂ) ^ 2) * Polynomial.X ^ ℓ)) := by
  intro E F H W hEF hw hterminal
  let cd : InnerProductSpace.Core ℂ V :=
    { inner := fun x y => B x y
      conj_inner_symm := fun x y => (hsym y x).symm
      re_inner_nonneg := fun x => by
        by_cases hx : x = 0
        · subst x
          simp
        · exact (hpos x hx).le
      add_left := fun x y z => by
        rw [map_add, LinearMap.add_apply]
      smul_left := fun x y a => by
        rw [map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul]
        rfl
      definite := fun x hx => by
        by_contra hx0
        have h := hpos x hx0
        rw [hx] at h
        simp at h }
  letI : InnerProductSpace.Core ℂ V := cd
  letI : NormedAddCommGroup V := InnerProductSpace.Core.toNormedAddCommGroup
  letI : InnerProductSpace ℂ V := InnerProductSpace.ofCore cd.toCore
  let L := LieAlgebra.SpecialLinear.sl (Fin 2) ℂ
  let axes : Fin 2 ↪ Fin (n + 2) := Fin.castLEEmb (by omega)
  let corner := TauCeti.glEmbedding ℂ axes
  let D₂ : L →ₗ⁅ℂ⁆ Module.End ℂ V := D.comp (corner.comp L.incl)
  letI : LieRingModule L V := LieRingModule.compLieHom V D₂
  letI : LieModule ℂ L V := LieModule.compLieHom V D₂
  have hE : LieModule.toEnd ℂ L V (TauCeti.slFinTwoBasis ℂ 0) = E := by
    change D₂ _ = E
    rw [TauCeti.slFinTwoBasis_zero]
    change D (corner (Matrix.single (0 : Fin 2) 1 1)) = E
    rw [TauCeti.glEmbedding_single]
    rfl
  have hF : LieModule.toEnd ℂ L V (TauCeti.slFinTwoBasis ℂ 1) = F := by
    change D₂ _ = F
    rw [TauCeti.slFinTwoBasis_one]
    change D (corner (Matrix.single (1 : Fin 2) 0 1)) = F
    rw [TauCeti.glEmbedding_single]
    rfl
  have hH : LieModule.toEnd ℂ L V (TauCeti.slFinTwoBasis ℂ 2) = H := by
    change D₂ _ = H
    rw [TauCeti.slFinTwoBasis_two]
    change D (corner (Matrix.single (0 : Fin 2) 0 1 - Matrix.single 1 1 1)) = H
    rw [map_sub, map_sub, TauCeti.glEmbedding_single, TauCeti.glEmbedding_single]
    rfl
  have hmoment := suTwoMomentIdentityLie V
  dsimp only at hmoment
  rw [hE, hF, hH] at hmoment
  have hm := hmoment hEF K w hw
  have hnorm (x : V) : ‖x‖ ^ 2 = (B x x).re :=
    InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) x
  simp only [hnorm] at hm
  -- Xiaο (4) supplies the terminal vector. Stabilization of the kernels
  -- gives the finrank cutoff on the same vector, even if P+1 exceeds it.
  let d := Module.finrank ℂ V
  have hd : (F ^ d) w = 0 := LinearMap.mem_ker.mp
    (Module.End.ker_pow_le_ker_pow_finrank F (P + 1) (LinearMap.mem_ker.mpr hterminal))
  let term (ℓ : ℕ) : Polynomial ℂ :=
    Polynomial.C (Complex.ofReal (B ((F ^ ℓ) w) ((F ^ ℓ) w)).re /
      (ℓ.factorial : ℂ) ^ 2) * Polynomial.X ^ ℓ
  have extend (a : ℕ) (ha : a ≤ max d (P + 1)) (ha0 : (F ^ a) w = 0) :
      (∑ ℓ ∈ Finset.range a, term ℓ) = ∑ ℓ ∈ Finset.range (max d (P + 1)), term ℓ := by
    refine Finset.sum_subset (Finset.range_mono ha) ?_
    intro ℓ _ hℓ
    have hale : a ≤ ℓ := Nat.le_of_not_gt (fun h => hℓ (Finset.mem_range.mpr h))
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hale
    have hz : (F ^ (a + j)) w = 0 := by
      rw [add_comm a j, pow_add, Module.End.mul_apply, ha0, map_zero]
    simp [term, hz]
  have hsum : (∑ ℓ ∈ Finset.range d, term ℓ) = ∑ ℓ ∈ Finset.range (P + 1), term ℓ :=
    (extend d (le_max_left _ _) hd).trans (extend (P + 1) (le_max_right _ _) hterminal).symm
  change B (W w) ((F ^ K) w) =
    Polynomial.eval (-1) (Polynomial.derivative^[K] (∑ ℓ ∈ Finset.range (P + 1), term ℓ))
  rw [← hsum]
  exact hm

private theorem initialOverlap_asc_pos {b : ℕ} (hb : 0 < b) (s : ℕ) :
    0 < b.ascFactorial s := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hb)
  exact Nat.ascFactorial_pos n s

-- Xiao (5)–(6) split the same factorial of length K+s at both K and s.
private theorem initialOverlap_cancel (b s K : ℕ) (hb : 0 < b) :
    ((b + s).ascFactorial K : ℂ) / (b.ascFactorial K : ℂ) /
      ((b + K).ascFactorial s : ℂ) = 1 / (b.ascFactorial s : ℂ) := by
  have h : b.ascFactorial s * (b + s).ascFactorial K =
      b.ascFactorial K * (b + K).ascFactorial s := by
    rw [Nat.ascFactorial_mul_ascFactorial, Nat.ascFactorial_mul_ascFactorial, add_comm s K]
  have hc : (b.ascFactorial s : ℂ) * ((b + s).ascFactorial K : ℂ) =
      (b.ascFactorial K : ℂ) * ((b + K).ascFactorial s : ℂ) := by exact_mod_cast h
  have h₁ : (b.ascFactorial K : ℂ) ≠ 0 := by
    exact_mod_cast (initialOverlap_asc_pos hb K).ne'
  have h₂ : ((b + K).ascFactorial s : ℂ) ≠ 0 := by
    exact_mod_cast (initialOverlap_asc_pos (show 0 < b + K by omega) s).ne'
  have h₃ : (b.ascFactorial s : ℂ) ≠ 0 := by
    exact_mod_cast (initialOverlap_asc_pos hb s).ne'
  rw [div_div]
  exact (div_eq_div_iff (mul_ne_zero h₁ h₂) h₃).mpr (by simpa [mul_comm] using hc)
end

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

set_option maxHeartbeats 2000000

section
open scoped BigOperators InnerProductSpace
attribute [local instance 100] LieRing.ofAssociativeRing

-- Xiao's SU(2) moment lemma, between (4) and (5), is applied in the actual
-- GL module. The compiled Lie/inner-product proof builds orthogonal
-- complements using E*=F and applies the irreducible calculation on each summand.
-- The coordinator’s verified Tau Ceti complement API is a supplier for the
-- decomposition layer. This application uses the project’s checked Lie lemma.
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
      definite := fun x hx => by
        by_contra hx0
        have h := hpos x hx0
        rw [hx] at h
        simp at h }
  let _ : InnerProductSpace.Core ℂ V := cd
  let _ : NormedAddCommGroup V := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
  let _ : InnerProductSpace ℂ V := InnerProductSpace.ofCore cd.toCore
  let L := LieAlgebra.SpecialLinear.sl (Fin 2) ℂ
  let axes : Fin 2 ↪ Fin (n + 2) := Fin.castLEEmb (by omega)
  let corner := TauCeti.glEmbedding ℂ axes
  let D₂ : L →ₗ⁅ℂ⁆ Module.End ℂ V := D.comp (corner.comp L.incl)
  let _ : LieRingModule L V := LieRingModule.compLieHom V D₂
  let _ : LieModule ℂ L V := LieModule.compLieHom V D₂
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
    change D (corner ((LieAlgebra.SpecialLinear.singleSubSingle (0 : Fin 2) 1
      (1 : ℂ)).val)) = H
    rw [LieAlgebra.SpecialLinear.val_singleSubSingle, map_sub, map_sub, TauCeti.glEmbedding_single, TauCeti.glEmbedding_single]
    rfl
  have hmoment := suTwoMomentIdentityLie V
  dsimp only at hmoment
  rw [hE, hF, hH] at hmoment
  have hm := hmoment hEF K w hw
  have hnorm (x : V) : ‖x‖ ^ 2 = (B x x).re :=
    InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) x
  simp only [hnorm] at hm
  -- Xiao (4) supplies the terminal vector. Stabilization of the kernels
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
      rw [add_comm a j, pow_add, mul_apply_eq_comp, ha0, map_zero]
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


theorem InitialWeylRootPowerOverlap : (
∀ (n : Nat) (γ : Fin (n + 2) → Int),
  Antitone γ →
  (∀ i : Fin (n + 2), 0 ≤ γ i) →
  ∀ (V : Type*) [AddCommGroup V] [Module Complex V] [Module.Finite Complex V]
    (ρ : Representation Complex (Matrix.GeneralLinearGroup (Fin (n + 2)) Complex) V),
  Representation.IsIrreducible ρ →
  ∀ (hpoly : TauCeti.IsPolynomialRep ρ),
  (∃ v : V, v ≠ 0 ∧ v ∈ TauCeti.weightSpace ρ γ ∧
    ∀ (i j : Fin (n + 2)) (hij : i < j) (z : Complex),
      ρ (TauCeti.transvectionUnit (ne_of_lt hij) z) v = v) →
  ∀ (form : LinearMap (starRingEnd Complex) V (Module.Dual Complex V)),
  (∀ x y : V, form y x = star (form x y)) →
  (∀ x : V, x ≠ 0 → 0 < Complex.re (form x x)) →
  (∀ (u : Matrix.unitaryGroup (Fin (n + 2)) Complex) (x y : V),
    form (ρ (Unitary.toUnits u) x) (ρ (Unitary.toUnits u) y) = form x y) →
  let dE : Fin (n + 2) → Fin (n + 2) → Module.End Complex V :=
    fun i j => TauCeti.IsRationalRep.differential
      (TauCeti.IsPolynomialRep.isRationalRep hpoly) (Matrix.single i j 1)
  (∀ (i j : Fin (n + 2)) (x y : V), form (dE i j x) y = form x (dE j i y)) →
  letI : Module Rat (Module.End Complex V) :=
    Module.compHom (Module.End Complex V) (algebraMap Rat Complex)
  let F := dE 1 0
  let E := dE 0 1
  let H := dE 0 0 - dE 1 1
  let gW : Matrix.GeneralLinearGroup (Fin (n + 2)) Complex :=
    TauCeti.transvectionWeylElement (show (1 : Fin (n + 2)) ≠ 0 from Ne.symm Fin.zero_ne_one)
  let W := ρ gW
  ∀ (c : Fin n → Int),
  (∀ j : Fin n, γ (Fin.castSucc (Fin.succ j)) ≥ c j ∧
    c j ≥ γ (Fin.succ (Fin.succ j))) →
  let index : Fin n → Int := fun j => Int.ofNat (Fin.val j) + 2
  let p : Int := γ 0 - γ 1
  let s : Fin n → Int := fun j => c j - γ (Fin.succ (Fin.succ j))
  let S : Int := Finset.sum Finset.univ s
  let k : Int := p - S
  let b : Fin n → Int := fun j => γ 1 - c j + index j
  let a : Fin n → Int := fun j => b j + s j
  0 ≤ k →
  let μ : Fin (n + 2) → Int := Fin.cons (γ 0 - S) (Fin.cons (γ 1) c)
  let denom : Fin n → Nat := fun j => Nat.ascFactorial (Int.toNat (b j)) (Int.toNat (s j))
  ((gW : Matrix (Fin (n + 2)) (Fin (n + 2)) Complex) =
    1 - Matrix.single 0 0 1 - Matrix.single 1 1 1 + Matrix.single 1 0 1 - Matrix.single 0 1 1) ∧
  W = IsNilpotent.exp F * IsNilpotent.exp (-E) * IsNilpotent.exp F ∧
  (∀ j : Fin n, 2 ≤ index j ∧ index j ≤ b j ∧
    a j = γ 1 - γ (Fin.succ (Fin.succ j)) + index j ∧ 0 < denom j) ∧
  ∀ (w : V),
    form w w = 1 →
    w ∈ TauCeti.weightSpace ρ μ →
    (∀ i j : Fin (n + 2), i ≠ 0 → i < j → dE i j w = 0) →
    let overlap : Complex := form (W w) ((F ^ Int.toNat k) w)
    H w = (k : Complex) • w ∧
      overlap = (-1 : Complex) ^ Int.toNat S * (Nat.factorial (Int.toNat p) : Complex) /
        Finset.prod Finset.univ (fun j : Fin n => (denom j : Complex)) ∧
      overlap ≠ 0
) :=
(open scoped BigOperators in
by
  classical
  intro n γ hγ hγnonneg V _ _ _ ρ hirr hpoly htop form hsym hpos hunit dE hadj
    F E H gW W c hc index p s S k b a hk μ denom
  let _ : Module Rat (Module.End Complex V) := Module.compHom _ (algebraMap Rat Complex)
  -- Page 1 setup. These two identities are assertions about the representation,
  -- outside the binder for w. InitialLeviHighestLine, imported through
  -- RootStringNormMoments, gives these identities for the actual action.
  obtain ⟨hgW, hW, htail, _⟩ :=
    InitialLeviHighestLine n γ hγ hγnonneg V ρ hirr hpoly htop
      form hsym hpos hunit hadj c hc hk
  change W = IsNilpotent.exp F * IsNilpotent.exp (-E) * IsNilpotent.exp F at hW
  have hb (j : Fin n) : 0 < b j :=
    lt_of_lt_of_le (lt_of_lt_of_le (by decide : (0 : Int) < 2) (htail j).1) (htail j).2.1
  have hs (j : Fin n) : 0 ≤ s j := sub_nonneg.mpr (hc j).2
  have hdenom (j : Fin n) : 0 < denom j :=
    initialOverlap_asc_pos (by have := hb j; omega : 0 < Int.toNat (b j)) _
  refine ⟨hgW, hW, fun j => ⟨(htail j).1, (htail j).2.1, (htail j).2.2, hdenom j⟩, ?_⟩
  intro w hwnorm hwweight hwhigh overlap
  -- Xiao (1)–(4) supply the normalized root-string moments and termination.
  obtain ⟨_, hterminal, _, _, _, hHw, _, _⟩ :=
    RootStringNormMoments n γ hγ hγnonneg V ρ hirr hpoly htop
      form hsym hpos hunit hadj c hc hk w hwnorm hwweight hwhigh
  change H w = (k : Complex) • w at hHw
  have heq : overlap = (-1 : Complex) ^ Int.toNat S * (Nat.factorial (Int.toNat p) : Complex) /
      ∏ j : Fin n, (denom j : Complex) := by
    let K := Int.toNat k
    let P := Int.toNat p
    let T := Int.toNat S
    have hS : 0 ≤ S := Finset.sum_nonneg fun j _ => hs j
    have hp : p = k + S := by change p = p - S + S; omega
    have hP : P = K + T := by
      change Int.toNat p = Int.toNat k + Int.toNat S
      rw [hp, Int.toNat_add hk hS]
    have hK : (K : Int) = k := Int.toNat_of_nonneg hk
    have hHw' : H w = (K : Complex) • w := by
      rw [hHw, ← hK, Int.cast_natCast]
    let G : Polynomial Complex :=
      ∑ ℓ ∈ Finset.range (P + 1),
        Polynomial.C (Complex.ofReal (form ((F ^ ℓ) w) ((F ^ ℓ) w)).re /
          (ℓ.factorial : Complex) ^ 2) * Polynomial.X ^ ℓ
    have hm : overlap = Polynomial.eval (-1) (Polynomial.derivative^[K] G) := by
      change form (W w) ((F ^ K) w) = _
      rw [hW]
      exact initialOverlap_moment (n := n)
        (TauCeti.IsRationalRep.differential (TauCeti.IsPolynomialRep.isRationalRep hpoly))
        form hsym hpos P K w (hadj 0 1) hHw' hterminal
    -- The registered derivative proves (5) on the same range(P+1) polynomial.
    have hderiv := BranchingMomentDerivative n γ hγ hγnonneg V ρ hirr hpoly htop
      form hsym hpos hunit hadj c hc hk w hwnorm hwweight hwhigh
    let rise (x : Int) (l : Nat) : Complex := (Nat.ascFactorial (Int.toNat x) l : Complex)
    let R := ∏ j : Fin n, rise (a j) K / rise (b j) K
    let base (j : Fin n) := Int.toNat (b j + k)
    let shifted (j : Fin n) := rise (b j + k) (Int.toNat (s j))
    let D := ∏ j : Fin n, shifted j
    let Q : Polynomial Complex := Polynomial.C (1 / D) *
      ∏ j : Fin n, (RisingFactorial Complex (Int.toNat (s j))).comp
        (Polynomial.X + Polynomial.C (base j : Complex))
    obtain ⟨_, _, hEval, hdeg, hlead⟩ := RisingFactorialRatioPolynomial n γ c hγ hγnonneg hc hk
    have hEval' (l : Nat) : Polynomial.eval (l : Complex) Q =
        ∏ j : Fin n, rise (a j + k) l / rise (b j + k) l := hEval l
    have hdeg' : Q.degree = (T : WithBot Nat) := hdeg
    have hlead' : Q.leadingCoeff = 1 / D := hlead
    have hcoeff : Q.coeff T = 1 / D := by
      rw [← Polynomial.natDegree_eq_of_degree_eq_some hdeg']
      exact hlead'
    -- The same-version FiniteDifference verification has the alternating sign
    -- used in (5). Apply the compiled project endpoint with its degree bound.
    have hdiff := PolynomialFiniteDifferenceIdentity T Q hdeg'.le
    have hdiff' : (∑ ℓ ∈ Finset.range (T + 1),
        (-1 : Complex) ^ ℓ * (T.choose ℓ : Complex) *
          (∏ j : Fin n, rise (a j + k) ℓ / rise (b j + k) ℓ)) =
        (-1 : Complex) ^ T * (T.factorial : Complex) * (1 / D) := by
      simpa only [hEval', hcoeff] using hdiff
    have hD : D ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun j _ => ?_
      have hbase : 0 < base j := by
        have := hb j
        change 0 < Int.toNat (b j + k)
        omega
      change (Nat.ascFactorial (base j) (Int.toNat (s j)) : Complex) ≠ 0
      exact_mod_cast (initialOverlap_asc_pos hbase (Int.toNat (s j))).ne'
    -- Xiao (6) uses the degree-S coefficient and two orders of the rising
    -- factorial split, plus the integer equality p-k=S before cancellation.
    have hratio : R / D = 1 / ∏ j : Fin n, (denom j : Complex) := by
      change (∏ j : Fin n, rise (a j) K / rise (b j) K) /
          (∏ j : Fin n, shifted j) = _
      rw [← Finset.prod_div_distrib, ← Finset.prod_const_one (s := Finset.univ (α := Fin n)),
        ← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      have hb0 : 0 ≤ b j := (hb j).le
      have hbn : 0 < Int.toNat (b j) := by have := hb j; omega
      simp only [rise, shifted, denom, a, Int.toNat_add hb0 (hs j), Int.toNat_add hb0 hk]
      exact initialOverlap_cancel (Int.toNat (b j)) (Int.toNat (s j)) K hbn
    have hfall : (T.factorial : Complex) * (P.descFactorial K : Complex) =
        (P.factorial : Complex) := by
      have hsub : P - K = T := by omega
      have hh := Nat.factorial_mul_descFactorial (n := P) (k := K) (by omega)
      rw [hsub] at hh
      exact_mod_cast hh
    change Polynomial.eval (-1) (Polynomial.derivative^[K] G) =
      (P.descFactorial K : Complex) * R * ∑ ℓ ∈ Finset.range (T + 1),
        (-1 : Complex) ^ ℓ * (T.choose ℓ : Complex) *
          (∏ j : Fin n, rise (a j + k) ℓ / rise (b j + k) ℓ) at hderiv
    rw [hm, hderiv, hdiff']
    calc
      _ = (-1 : Complex) ^ T * ((T.factorial : Complex) * (P.descFactorial K : Complex)) *
          (R / D) := by field_simp [hD]
      _ = _ := by rw [hfall, hratio, mul_one_div]
  refine ⟨hHw, heq, ?_⟩
  · rw [heq]
    have hden : (∏ j : Fin n, (denom j : Complex)) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun j _ => ?_
      exact_mod_cast (hdenom j).ne'
    have hfac : (Nat.factorial (Int.toNat p) : Complex) ≠ 0 := by
      exact_mod_cast (Nat.factorial_pos (Int.toNat p)).ne'
    -- The calculation above also gives nonvanishing for empty tail.
    exact div_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hfac) hden
)

#print axioms InitialWeylRootPowerOverlap

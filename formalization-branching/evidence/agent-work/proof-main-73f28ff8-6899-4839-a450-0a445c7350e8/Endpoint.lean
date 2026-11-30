import TauCeti.RepresentationTheory.ClassicalGroups.Differential.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Transvection
import TauCeti.RepresentationTheory.ClassicalGroups.Weight.Differential
import TauCeti.RepresentationTheory.ClassicalGroups.Branching.Canonical
import TauCeti.RepresentationTheory.ClassicalGroups.Branching.ContravariantForm
import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.ContravariantForm
import TauCeti.RepresentationTheory.ClassicalGroups.GelfandTsetlin.Basis
import TauCeti.Algebra.Lie.Sl2.Classification
import TauCeti.Algebra.Lie.Sl2.CompleteReducibility
import FoulkesBranching.InitialLeviHighestLine
import FoulkesBranching.RootStringNormMoments

set_option maxHeartbeats 2000000

namespace RootPowerLeviHighestVectorsDetail

open TauCeti Representation

attribute [local instance 100] LieRing.ofAssociativeRing

private theorem lowerWeight {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ (GL (Fin (n + 2)) ℂ) V} (hρ : IsRationalRep ρ)
    {μ : Fin (n + 2) → ℤ} {x : V} (hx : x ∈ weightSpace ρ μ) :
    hρ.differential (Matrix.single 1 0 1) x ∈
      weightSpace ρ (μ + (Pi.single 1 1 - Pi.single 0 1)) := by
  have h10 : (1 : Fin (n + 2)) ≠ 0 := Fin.zero_ne_one.symm
  obtain ⟨N, A, hN, _, hA⟩ := branchingRootPolynomial hρ h10
  have hshift := apply_mem_weightSpace_of_forall_transvectionUnit_eq_sum_smul
    h10 hA hx hN
  rwa [one_nsmul, branchingRootLinearCoefficient hρ h10 hN A hA] at hshift

private theorem commuteLowering {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    (D : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ →ₗ⁅ℂ⁆ Module.End ℂ V)
    {i j : Fin (n + 2)} (hi : i ≠ 0) (hij : i < j) :
    Commute (D (Matrix.single i j 1)) (D (Matrix.single 1 0 1)) := by
  have hi' : 0 < i := Fin.pos_iff_ne_zero.mpr hi
  have hj : j ≠ 1 := by
    intro h
    subst j
    change 0 < i.val at hi'
    change i.val < 1 at hij
    omega
  let A : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ := Matrix.single i j 1
  let B : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ := Matrix.single 1 0 1
  have hbr : ⁅A, B⁆ = 0 := by
    simp [A, B, Ring.lie_def, hj, Ne.symm hi]
  have h := D.map_lie A B
  rw [hbr, map_zero, Ring.lie_def] at h
  exact sub_eq_zero.mp h.symm

private theorem weylWeight {r : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (GL (Fin r) ℂ) V) {i j : Fin r} (hij : i ≠ j)
    {μ : Fin r → ℤ} {x : V} (hx : x ∈ weightSpace ρ μ) :
    ρ (transvectionWeylElement hij) x ∈ weightSpace ρ (μ ∘ Equiv.swap i j) := by
  let g : GL (Fin r) ℂ := transvectionWeylElement hij
  rw [mem_weightSpace_iff]
  intro t
  have hconj : diagGL t * g = g * diagGL (t ∘ Equiv.swap i j) := by
    apply inv_mul_eq_iff_eq_mul.mp
    rw [← mul_assoc]
    simpa only [g, transvectionWeylElement_inv, Equiv.swap_comm j i] using
      transvectionWeylElement_mul_diagGL_mul_inv hij.symm t
  change ρ (diagGL t) (ρ g x) = _
  rw [← mul_apply_eq_comp, ← map_mul, hconj, map_mul, mul_apply_eq_comp,
    apply_of_mem_weightSpace hx, map_smul]
  rw [show (⇑(Equiv.swap i j) : Fin r → Fin r) =
    ⇑((Equiv.swap i j)⁻¹ : Equiv.Perm (Fin r)) from rfl, weightChar_comp_perm]
  rfl

private theorem rootFixes {r : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ (GL (Fin r) ℂ) V} (hρ : IsRationalRep ρ)
    {i j : Fin r} (hij : i ≠ j) {x : V}
    (hx : hρ.differential (Matrix.single i j 1) x = 0) (t : ℂ) :
    ρ (transvectionUnit hij t) x = x := by
  let _ : Module ℚ (Module.End ℂ V) := Module.compHom _ (algebraMap ℚ ℂ)
  let _ : Module ℚ V := Module.compHom V (algebraMap ℚ ℂ)
  let _ : IsScalarTower ℚ (Module.End ℂ V) V := ⟨fun _ _ _ => rfl⟩
  let D := t • hρ.differential (Matrix.single i j 1)
  obtain ⟨hn, he⟩ := branchingTransvectionExp hρ hij t
  change IsNilpotent D at hn
  change ρ (transvectionUnit hij t) = IsNilpotent.exp D at he
  have hd : D ^ 1 • x = 0 := by
    change (D ^ 1) x = 0
    simp [D, hx]
  rw [he]
  change IsNilpotent.exp D • x = x
  rw [IsNilpotent.exp_smul_eq_sum hd hn]
  simp

private theorem signedFirstRoot {n : ℕ}
    (g : GL (Fin (n + 2)) ℂ)
    (hg : (g : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ) =
      1 - Matrix.single 0 0 1 - Matrix.single 1 1 1 +
        Matrix.single 1 0 1 - Matrix.single 0 1 1)
    {j : Fin (n + 2)} (hj0 : j ≠ 0) (hj1 : j ≠ 1) (t : ℂ) :
    transvectionUnit hj0.symm t * g = g * transvectionUnit hj1.symm (-t) := by
  have h01 : (0 : Fin (n + 2)) ≠ 1 := Fin.zero_ne_one
  have hleft : Matrix.single (0 : Fin (n + 2)) j t * (g : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ) =
      Matrix.single 0 j t := by
    simp [hg, mul_sub, mul_add, hj0, hj1]
  have hright : (g : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ) * Matrix.single 1 j (-t) =
      Matrix.single 0 j t := by
    simp [hg, sub_mul, add_mul, h01, Matrix.single_neg]
  apply Units.ext
  simp only [Units.val_mul, coe_transvectionUnit_eq_one_add_single, add_mul, mul_add,
    one_mul, mul_one, hleft, hright]

private theorem weylHighest {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ (GL (Fin (n + 2)) ℂ) V} (hρ : IsRationalRep ρ)
    {x : V} (hx : ∀ i j : Fin (n + 2), i ≠ 0 → i < j →
      hρ.differential (Matrix.single i j 1) x = 0) :
    let g : GL (Fin (n + 2)) ℂ := transvectionWeylElement Fin.zero_ne_one.symm
    ((g : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ) =
      1 - Matrix.single 0 0 1 - Matrix.single 1 1 1 +
        Matrix.single 1 0 1 - Matrix.single 0 1 1) →
    ∀ i j : Fin (n + 2), i ≠ 1 → j ≠ 1 → i < j →
      hρ.differential (Matrix.single i j 1) (ρ g x) = 0 := by
  intro g hg i j hi hj hij
  apply hρ.differential_single_apply_eq_zero hij.ne
  intro t
  have hj0 : j ≠ 0 := Fin.pos_iff_ne_zero.mp ((Fin.zero_le i).trans_lt hij)
  rw [← mul_apply_eq_comp, ← map_mul]
  by_cases hi0 : i = 0
  · subst i
    have hjpos : (1 : Fin (n + 2)) < j := by
      have hj' := Fin.pos_iff_ne_zero.mpr hj0
      have hle : (1 : Fin (n + 2)) ≤ j := hj'
      exact lt_of_le_of_ne hle hj.symm
    rw [signedFirstRoot g hg hj0 hj t, map_mul, mul_apply_eq_comp,
      rootFixes hρ hj.symm (hx 1 j Fin.zero_ne_one.symm hjpos) (-t)]
  · have hcomm : Commute (transvectionUnit hij.ne t) g :=
      commute_transvectionUnit_transvectionWeylElement Fin.zero_ne_one.symm hij.ne
        (Ne.symm hi0) hj hi.symm hj0 t
    rw [hcomm.eq, map_mul, mul_apply_eq_comp, rootFixes hρ hij.ne (hx i j hi0 hij) t]

end RootPowerLeviHighestVectorsDetail

theorem RootPowerLeviHighestVectors : (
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
  ∀ (B : LinearMap (starRingEnd Complex) V (Module.Dual Complex V)),
  (∀ x y : V, B y x = star (B x y)) →
  (∀ x : V, x ≠ 0 → 0 < Complex.re (B x x)) →
  (∀ (u : Matrix.unitaryGroup (Fin (n + 2)) Complex) (x y : V),
    B (ρ (Unitary.toUnits u) x) (ρ (Unitary.toUnits u) y) = B x y) →
  let dE : Fin (n + 2) → Fin (n + 2) → Module.End Complex V :=
    fun i j => TauCeti.IsRationalRep.differential
      (TauCeti.IsPolynomialRep.isRationalRep hpoly) (Matrix.single i j 1)
  (∀ (i j : Fin (n + 2)) (x y : V), B (dE i j x) y = B x (dE j i y)) →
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
  let p : Int := γ 0 - γ 1
  let s : Fin n → Int := fun j => c j - γ (Fin.succ (Fin.succ j))
  let S : Int := Finset.sum Finset.univ s
  let k : Int := p - S
  let bTail : Fin n → Int := fun j => γ 1 - c j + (Int.ofNat j.val + 2)
  let aTail : Fin n → Int := fun j => bTail j + s j
  0 ≤ k →
  let μ : Fin (n + 2) → Int := Fin.cons (γ 0 - S) (Fin.cons (γ 1) c)
  ((gW : Matrix (Fin (n + 2)) (Fin (n + 2)) Complex) =
    1 - Matrix.single 0 0 1 - Matrix.single 1 1 1 + Matrix.single 1 0 1 - Matrix.single 0 1 1) ∧
  W = IsNilpotent.exp F * IsNilpotent.exp (-E) * IsNilpotent.exp F ∧
  (∀ j : Fin n,
    2 ≤ Int.ofNat j.val + 2 ∧ Int.ofNat j.val + 2 ≤ bTail j ∧
      aTail j = γ 1 - γ (Fin.succ (Fin.succ j)) + (Int.ofNat j.val + 2)) ∧
  ∀ (w : V),
    B w w = 1 →
    w ∈ TauCeti.weightSpace ρ μ →
    (∀ i j : Fin (n + 2), i ≠ 0 → i < j → dE i j w = 0) →
    H w = (k : Complex) • w ∧
    ∀ (b d : Nat),
      Int.ofNat b + Int.ofNat d ≤ k →
      let _h : Int := k - Int.ofNat b - Int.ofNat d
      let v_b := (F ^ b) w
      let z_d := W ((F ^ d) w)
      let μ_b : Fin (n + 2) → Int :=
        Fin.cons (γ 0 - S - Int.ofNat b) (Fin.cons (γ 1 + Int.ofNat b) c)
      let ν_d : Fin (n + 2) → Int :=
        Fin.cons (γ 1 + Int.ofNat d) (Fin.cons (γ 0 - S - Int.ofNat d) c)
      (v_b ≠ 0 ∧ v_b ∈ TauCeti.weightSpace ρ μ_b ∧
        ∀ i j : Fin (n + 2), i ≠ 0 → i < j → dE i j v_b = 0) ∧
      (z_d ≠ 0 ∧ z_d ∈ TauCeti.weightSpace ρ ν_d ∧
        ∀ i j : Fin (n + 2), i ≠ 1 → j ≠ 1 → i < j → dE i j z_d = 0)
) :=
((open RootPowerLeviHighestVectorsDetail TauCeti Representation in
by
  classical
  intro n γ hγ hγnonneg V _ _ _ ρ hirr hpoly htop B hsym hpos hunit
    dE hadj F E H gW W c hc p s S k bTail aTail hk μ
  let hρ := IsPolynomialRep.isRationalRep hpoly
  -- Xiao's setup on page 1 supplies the signed Weyl word, tail bounds, and
  -- the H-eigenvalue on the initial line. The line characterization identifies w.
  obtain ⟨hgW, hW, htail, L, ⟨_, hL, _, hH⟩, _⟩ :=
    InitialLeviHighestLine n γ hγ hγnonneg V ρ hirr hpoly htop B hsym hpos hunit hadj c hc hk
  refine ⟨hgW, hW, htail, ?_⟩
  intro w hwnorm hwweight hwhigh
  refine ⟨hH w ((hL w).mpr ⟨hwweight, hwhigh⟩), ?_⟩
  -- Xiao (4) supplies nonvanishing for both exponents under the two-power bound.
  have hnonzero : ∀ r t : ℕ, (r : ℤ) + (t : ℤ) ≤ k → (F ^ r) w ≠ 0 :=
    (RootStringNormMoments n γ hγ hγnonneg V ρ hirr hpoly htop
      B hsym hpos hunit hadj c hc hk w hwnorm hwweight hwhigh).2.2.1
  let weights : ℕ → Fin (n + 2) → ℤ := fun r =>
    Fin.cons (γ 0 - S - (r : ℤ)) (Fin.cons (γ 1 + (r : ℤ)) c)
  -- Xiao (1) and the changed-Levi argument on page 4 use the commuting
  -- matrix units. The full torus weight follows from the linear coefficient
  -- of the root subgroup, so the induction tracks the omitted axis too.
  have hpower (r : ℕ) : (F ^ r) w ∈ weightSpace ρ (weights r) ∧
      ∀ i j : Fin (n + 2), i ≠ 0 → i < j → dE i j ((F ^ r) w) = 0 := by
    induction r with
    | zero =>
      simpa [weights, μ] using And.intro hwweight hwhigh
    | succ r ih =>
      rw [pow_succ', mul_apply_eq_comp]
      constructor
      · have hshift : weights (r + 1) =
            weights r + (Pi.single (1 : Fin (n + 2)) 1 - Pi.single 0 1) := by
          funext i
          refine Fin.cases ?_ (Fin.cases ?_ ?_) i
          · simp [weights]
            omega
          · simp [weights, Fin.zero_ne_one.symm]
            omega
          · intro j
            simp [weights, Fin.succ_succ_ne_one, Fin.succ_ne_zero]
        rw [hshift]
        exact lowerWeight hρ ih.1
      · intro i j hi hij
        have hcomm : Commute (dE i j) F := commuteLowering hρ.differential hi hij
        change ((dE i j * F) ((F ^ r) w)) = 0
        rw [hcomm.eq, mul_apply_eq_comp, ih.2 i j hi hij, map_zero]
  intro b d hbd _ v_b z_d μ_b ν_d
  have hbd' : (d : ℤ) + (b : ℤ) ≤ k := by rwa [add_comm]
  refine ⟨⟨hnonzero b d hbd, (hpower b).1, (hpower b).2⟩, ?_, ?_, ?_⟩
  · intro hz
    apply hnonzero d b hbd'
    have h := congrArg (ρ gW⁻¹) hz
    change ρ gW⁻¹ (ρ gW ((F ^ d) w)) = ρ gW⁻¹ 0 at h
    rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, map_zero] at h
    exact h
  · -- Page 4 swaps the two coordinates by conjugating the diagonal torus.
    have hswap : weights d ∘ Equiv.swap (1 : Fin (n + 2)) 0 = ν_d := by
      funext i
      refine Fin.cases ?_ (Fin.cases ?_ ?_) i
      · simp [weights, ν_d]
      · simp [weights, ν_d]
      · intro j
        simp [weights, ν_d, Equiv.swap_apply_of_ne_of_ne (Fin.succ_succ_ne_one j)
          (Fin.succ_ne_zero _)]
    rw [← hswap]
    exact weylWeight ρ Fin.zero_ne_one.symm (hpower d).1
  · -- Page 4 leaves the root-vector signs implicit. Multiplying by the
    -- checked Weyl block gives the minus sign on the shared axis. Tail roots
    -- commute with the Weyl element. We transport fixation at all parameters
    -- and then apply the differential criterion.
    exact weylHighest hρ (hpower d).2 hgW
))

#print axioms RootPowerLeviHighestVectors

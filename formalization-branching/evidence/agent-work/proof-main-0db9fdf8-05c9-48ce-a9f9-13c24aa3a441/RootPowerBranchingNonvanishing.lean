import TauCeti.RepresentationTheory.ClassicalGroups.Differential.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Transvection
import TauCeti.RepresentationTheory.ClassicalGroups.Weight.Differential
import TauCeti.RepresentationTheory.ClassicalGroups.Branching.Canonical
import TauCeti.RepresentationTheory.ClassicalGroups.Branching.ContravariantForm
import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.ContravariantForm
import TauCeti.RepresentationTheory.ClassicalGroups.GelfandTsetlin.Basis
import TauCeti.Algebra.Lie.Sl2.Classification
import TauCeti.Algebra.Lie.Sl2.CompleteReducibility
import FoulkesBranching.InitialWeylRootPowerOverlap
import FoulkesBranching.RootPowerLeviHighestVectors
import FoulkesBranching.WeylRootPowerOverlapTransfer
import FoulkesBranching.AdmissibleBranchParameters
import FoulkesBranching.InitialLeviHighestLine

set_option maxHeartbeats 2000000

namespace RootPowerBranchingNonvanishingDetail

open TauCeti Representation

-- In the converse after (6), the same signed Weyl matrix moves target
-- weights back to source weights. The signs cancel on the torus.
private theorem transportWeight {r : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (GL (Fin r) ℂ) V) {i j : Fin r} (hij : i ≠ j)
    {weight : Fin r → ℤ} {x : V} (hx : x ∈ weightSpace ρ weight) :
    ρ (transvectionWeylElement hij) x ∈ weightSpace ρ (weight ∘ Equiv.swap i j) := by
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

private theorem tailNeOne {n : ℕ} (j : Fin n) :
    j.succ.succ ≠ (1 : Fin (n + 2)) := by
  intro h
  have hv := congrArg Fin.val h
  simp only [Fin.val_succ, Fin.val_one] at hv
  omega

private theorem swapBranchWeight {n : ℕ} (A C : ℤ) (c : Fin n → ℤ) :
    Fin.cons A (Fin.cons C c) ∘ Equiv.swap (1 : Fin (n + 2)) 0 =
      Fin.cons C (Fin.cons A c) := by
  funext i
  cases i using Fin.cases with
  | zero => simp
  | succ i =>
    cases i using Fin.cases with
    | zero => simp
    | succ j => simp [Equiv.swap_apply_of_ne_of_ne (tailNeOne j) (Fin.succ_ne_zero j.succ)]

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

-- For the line comparison after (6) we map both target vectors by W.
-- This gives the reverse transport on the retained roots. In this direction
-- the root from axis 0 to a tail axis keeps its transvection parameter.
private theorem transportHighest {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ (GL (Fin (n + 2)) ℂ) V} (hρ : IsRationalRep ρ) {x : V}
    (hx : ∀ i j : Fin (n + 1), i < j →
      hρ.differential
        (Matrix.single ((1 : Fin (n + 2)).succAbove i) ((1 : Fin (n + 2)).succAbove j) 1) x = 0) :
    ∀ i j : Fin (n + 2), i ≠ 0 → i < j →
      hρ.differential (Matrix.single i j 1)
        (ρ (transvectionWeylElement (Ne.symm Fin.zero_ne_one : (1 : Fin (n + 2)) ≠ 0)) x) = 0 := by
  let h10 : (1 : Fin (n + 2)) ≠ 0 := Ne.symm Fin.zero_ne_one
  let g : GL (Fin (n + 2)) ℂ := transvectionWeylElement h10
  let f := (1 : Fin (n + 2)).succAbove
  have hconj (i j : Fin (n + 1)) (hij : i < j) (t : ℂ) :
      g * transvectionUnit (fun h => hij.ne (Fin.succAbove_right_injective h) : f i ≠ f j) t * g⁻¹ =
        transvectionUnit (Fin.succ_lt_succ_iff.mpr hij).ne t := by
    cases j using Fin.cases with
    | zero => exact (Fin.not_lt_zero _ hij).elim
    | succ j =>
      cases i using Fin.cases with
      | zero =>
        simpa only [g, f, Fin.one_succAbove_zero, Fin.one_succAbove_succ,
          Fin.succ_zero_eq_one, transvectionWeylElement_inv] using
            (transvectionWeylElement_mul_transvectionUnit_mul_inv_left (A := ℂ)
              h10 (Fin.succ_ne_zero j.succ).symm (tailNeOne j).symm t)
      | succ i =>
        have h : i.succ.succ ≠ j.succ.succ := (Fin.succ_lt_succ_iff.mpr hij).ne
        simpa only [g, f, Fin.one_succAbove_succ, transvectionWeylElement_inv] using
          (transvectionWeylElement_mul_transvectionUnit_mul_inv_of_ne (A := ℂ)
            h10 h (Fin.succ_ne_zero i.succ).symm (tailNeOne j)
            (tailNeOne i).symm (Fin.succ_ne_zero j.succ) t)
  intro i j hi hij
  have hj : j ≠ 0 := Fin.pos_iff_ne_zero.mp ((Fin.zero_le i).trans_lt hij)
  obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hi
  obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hj
  change i.succ < j.succ at hij
  have hij' : i < j := Fin.succ_lt_succ_iff.mp hij
  apply hρ.differential_single_apply_eq_zero hij.ne
  intro t
  have h := congrArg (fun a : GL (Fin (n + 2)) ℂ => ρ (a * g) x) (hconj i j hij' t)
  simp only [mul_assoc, inv_mul_cancel, mul_one, map_mul, mul_apply_eq_comp] at h
  have hfix := rootFixes hρ (fun e => hij'.ne (Fin.succAbove_right_injective e)) (hx i j hij') t
  rw [hfix] at h
  exact h.symm

private theorem scalarOfCommonLine {V : Type*} [AddCommGroup V] [Module ℂ V]
    {u v x : V} (hu : u ≠ 0) (hv : v ≠ 0)
    (huLine : u ∈ (ℂ ∙ x : Submodule ℂ V)) (hvLine : v ∈ (ℂ ∙ x : Submodule ℂ V)) :
    ∃ a : ℂ, a ≠ 0 ∧ a • u = v := by
  obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp huLine
  have hb0 : b ≠ 0 := fun h => hu (by simpa [h] using hb.symm)
  have hspan : (ℂ ∙ u : Submodule ℂ V) = ℂ ∙ x := by
    rw [← hb, Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr hb0)]
  rw [← hspan] at hvLine
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hvLine
  exact ⟨a, fun h => hv (by simpa [h] using ha.symm), ha⟩

end RootPowerBranchingNonvanishingDetail

theorem RootPowerBranchingNonvanishing : (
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
  let F := dE 1 0
  let E := dE 0 1
  let H := dE 0 0 - dE 1 1
  let gW : Matrix.GeneralLinearGroup (Fin (n + 2)) Complex :=
    TauCeti.transvectionWeylElement (show (1 : Fin (n + 2)) ≠ 0 from Ne.symm Fin.zero_ne_one)
  let W := ρ gW
  letI : Module Rat (Module.End Complex V) :=
    Module.compHom (Module.End Complex V) (algebraMap Rat Complex)
  ∀ (c : Fin n → Int),
  (∀ j : Fin n, γ (Fin.castSucc (Fin.succ j)) ≥ c j ∧
    c j ≥ γ (Fin.succ (Fin.succ j))) →
  let index : Fin n → Int := fun j => Int.ofNat j.val + 2
  let p : Int := γ 0 - γ 1
  let s : Fin n → Int := fun j => c j - γ (Fin.succ (Fin.succ j))
  let S : Int := Finset.sum Finset.univ s
  let k : Int := p - S
  let bTail : Fin n → Int := fun j => γ 1 - c j + index j
  let aTail : Fin n → Int := fun j => bTail j + s j
  0 ≤ k →
  let μ : Fin (n + 2) → Int := Fin.cons (γ 0 - S) (Fin.cons (γ 1) c)
  let isInitial : V → Prop := fun w =>
    w ∈ TauCeti.weightSpace ρ μ ∧
      ∀ i j : Fin (n + 2), i ≠ 0 → i < j → dE i j w = 0
  let denom : Complex := Finset.prod Finset.univ (fun j : Fin n =>
    (Nat.ascFactorial (Int.toNat (bTail j)) (Int.toNat (s j)) : Complex))
  let leviWeight : Int → Fin (n + 1) → Int := fun A => Fin.cons A c
  let isLeviHighest : Fin (n + 2) → Int → V → Prop := fun omitted A v =>
    (∀ i : Fin (n + 1),
      dE (Fin.succAbove omitted i) (Fin.succAbove omitted i) v =
        (Int.cast (leviWeight A i) : Complex) • v) ∧
    (∀ i j : Fin (n + 1), i < j → dE (Fin.succAbove omitted i) (Fin.succAbove omitted j) v = 0)
  let omittedWeight : Int → Int := fun A => γ 0 - S - (A - γ 1)
  let sourceWeight : Int → Fin (n + 2) → Int :=
    fun B => Fin.cons (omittedWeight B) (leviWeight B)
  let targetWeight : Int → Fin (n + 2) → Int :=
    fun D => Fin.cons D (Fin.cons (omittedWeight D) c)
  let rootWeight : Fin (n + 2) → Int := Fin.cons (-1) (Fin.cons 1 (fun _ : Fin n => 0))
  ((gW : Matrix (Fin (n + 2)) (Fin (n + 2)) Complex) =
    1 - Matrix.single 0 0 1 - Matrix.single 1 1 1 + Matrix.single 1 0 1 - Matrix.single 0 1 1) ∧
  W = IsNilpotent.exp F * IsNilpotent.exp (-E) * IsNilpotent.exp F ∧
  (∀ j : Fin n, 2 ≤ index j ∧ index j ≤ bTail j ∧
    aTail j = γ 1 - γ (Fin.succ (Fin.succ j)) + index j) ∧
  (∃! L : Submodule Complex V,
    Module.finrank Complex L = 1 ∧
    (∀ v : V, v ∈ L ↔ isInitial v) ∧
    (∃ w : V, w ∈ L ∧ form w w = 1)) ∧
  (∀ (w : V), form w w = 1 → isInitial w →
    H w = (k : Complex) • w ∧
    ∀ (b d : Nat), Int.ofNat b + Int.ofNat d ≤ k →
      let h : Int := k - Int.ofNat b - Int.ofNat d
      let v_b := (F ^ b) w
      let z_d := W ((F ^ d) w)
      let μ_b : Fin (n + 2) → Int :=
        Fin.cons (γ 0 - S - Int.ofNat b) (Fin.cons (γ 1 + Int.ofNat b) c)
      let ν_d : Fin (n + 2) → Int :=
        Fin.cons (γ 1 + Int.ofNat d) (Fin.cons (γ 0 - S - Int.ofNat d) c)
      (v_b ≠ 0 ∧ v_b ∈ TauCeti.weightSpace ρ μ_b ∧
        ∀ i j : Fin (n + 2), i ≠ 0 → i < j → dE i j v_b = 0) ∧
      (z_d ≠ 0 ∧ z_d ∈ TauCeti.weightSpace ρ ν_d ∧
        ∀ i j : Fin (n + 2), i ≠ 1 → j ≠ 1 → i < j → dE i j z_d = 0) ∧
      let overlap := form z_d ((F ^ Int.toNat h) v_b)
      overlap = (-1 : Complex) ^ (Int.toNat S + d) *
        (Nat.factorial (Int.toNat p) : Complex) / denom ∧ overlap ≠ 0) ∧
  ∀ (B D : Int) (h : Nat) (v z : V),
    v ≠ 0 → z ≠ 0 → isLeviHighest 0 B v → isLeviHighest 1 D z →
    (∀ i : Fin (n + 2), targetWeight D i = sourceWeight B i + Int.ofNat h * rootWeight i) →
    form z ((F ^ h) v) ≠ 0
) :=
(open TauCeti Representation RootPowerBranchingNonvanishingDetail in
by
  intro n γ hγ hγnonneg V _ _ _ ρ hIrred hpoly htop form hsym hpos hunit
    dE hadj F E H gW W c hc index p s S k bTail aTail hk μ isInitial
    denom leviWeight isLeviHighest omittedWeight sourceWeight targetWeight rootWeight
  -- The checked initial-overlap theorem combines (1)–(6). For (2), the
  -- registered norm proof derives the factors cited from Molev, arXiv:math/0211289v2,
  -- Proposition 2.4, by the adjoint recurrence for the ordered lowerers
  -- in (2.9)–(2.10) and factorial telescoping.
  obtain ⟨hmat, hW, htail, hbase⟩ :=
    InitialWeylRootPowerOverlap n γ hγ hγnonneg V ρ hIrred hpoly htop
      form hsym hpos hunit hadj c hc hk
  obtain ⟨_, _, _, hline⟩ :=
    InitialLeviHighestLine n γ hγ hγnonneg V ρ hIrred hpoly htop
      form hsym hpos hunit hadj c hc hk
  obtain ⟨L, ⟨hLdim, hLmem, hLunit, _⟩, _⟩ := hline
  obtain ⟨_, _, _, hpowers⟩ :=
    RootPowerLeviHighestVectors n γ hγ hγnonneg V ρ hIrred hpoly htop
      form hsym hpos hunit hadj c hc hk
  have normalized (w : V) (hwunit : form w w = 1) (hw : isInitial w) :
      H w = (k : ℂ) • w ∧
      ∀ (b d : ℕ), Int.ofNat b + Int.ofNat d ≤ k →
        let h : ℤ := k - Int.ofNat b - Int.ofNat d
        let v_b := (F ^ b) w
        let z_d := W ((F ^ d) w)
        let μ_b := Fin.cons (γ 0 - S - Int.ofNat b) (Fin.cons (γ 1 + Int.ofNat b) c)
        let ν_d := Fin.cons (γ 1 + Int.ofNat d) (Fin.cons (γ 0 - S - Int.ofNat d) c)
        (v_b ≠ 0 ∧ v_b ∈ weightSpace ρ μ_b ∧
          ∀ i j : Fin (n + 2), i ≠ 0 → i < j → dE i j v_b = 0) ∧
        (z_d ≠ 0 ∧ z_d ∈ weightSpace ρ ν_d ∧
          ∀ i j : Fin (n + 2), i ≠ 1 → j ≠ 1 → i < j → dE i j z_d = 0) ∧
        form z_d ((F ^ h.toNat) v_b) =
          (-1 : ℂ) ^ (S.toNat + d) * (p.toNat.factorial : ℂ) / denom ∧
        form z_d ((F ^ h.toNat) v_b) ≠ 0 := by
    obtain ⟨hHw, hbaseEq, hbaseNe⟩ := hbase w hwunit hw.1 hw.2
    refine ⟨hHw, ?_⟩
    intro b d hbd h v_b z_d μ_b ν_d
    obtain ⟨hvb, hzd⟩ := (hpowers w hwunit hw.1 hw.2).2 b d hbd
    refine ⟨hvb, hzd, ?_⟩
    -- The transport immediately after (6) contributes (-1)^d. The proof
    -- checks the nonnegative integer exponent before composing the F-powers.
    have hsum : h.toNat + b = (k - (d : ℤ)).toNat := by
      change (b : ℤ) + (d : ℤ) ≤ k at hbd
      change (k - (b : ℤ) - (d : ℤ)).toNat + b = (k - (d : ℤ)).toNat
      omega
    have hpower : (F ^ h.toNat) v_b = (F ^ (k - (d : ℤ)).toNat) w := by
      change (F ^ h.toNat) ((F ^ b) w) = _
      rw [← mul_apply_eq_comp, ← pow_add, hsum]
    have htransfer :=
      (WeylRootPowerOverlapTransfer n γ hγ hγnonneg V ρ hpoly hIrred htop
        form hsym hpos hunit hadj c hc hk w hwunit hw.1 hw.2 b d hbd).2
    change form z_d ((F ^ (k - (d : ℤ)).toNat) w) =
      (-1 : ℂ) ^ d * form (W w) ((F ^ k.toNat) w) at htransfer
    change form z_d ((F ^ h.toNat) v_b) =
      (-1 : ℂ) ^ (S.toNat + d) * (p.toNat.factorial : ℂ) / denom ∧
      form z_d ((F ^ h.toNat) v_b) ≠ 0
    rw [hpower, htransfer]
    refine ⟨?_, mul_ne_zero (pow_ne_zero _ (by norm_num)) hbaseNe⟩
    change form (W w) ((F ^ k.toNat) w) =
      (-1 : ℂ) ^ S.toNat * (p.toNat.factorial : ℂ) / denom at hbaseEq
    rw [hbaseEq, pow_add]
    ring
  refine ⟨hmat, hW, fun j => ⟨(htail j).1, (htail j).2.1, (htail j).2.2.1⟩,
    ⟨L, ⟨hLdim, hLmem, hLunit⟩, ?_⟩, normalized, ?_⟩
  · intro L' hL'
    ext v
    exact (hL'.2.1 v).trans (hLmem v).symm
  · intro B D h v z hv0 hz0 hv hz hshift
    obtain ⟨w, hwL, hwunit⟩ := hLunit
    have hw : isInitial w := (hLmem w).mp hwL
    -- The converse after (6) gives b, d and the exponent from the actual
    -- highest vectors and their ambient weight shift.
    obtain ⟨_, _, _, hoccurs, hparameters⟩ :=
      AdmissibleBranchParameters n γ hγ hγnonneg V ρ hIrred hpoly htop
        form hsym hpos hunit hadj c hc hk
    obtain ⟨hb, hd, hbd, hh⟩ :=
      (hparameters B D (h : ℤ)).mp ⟨⟨v, hv0, hv⟩, ⟨z, hz0, hz⟩,
        Int.natCast_nonneg h, hshift⟩
    let b := (B - γ 1).toNat
    let d := (D - γ 1).toNat
    have hbcast : (b : ℤ) = B - γ 1 := Int.toNat_of_nonneg hb
    have hdcast : (d : ℤ) = D - γ 1 := Int.toNat_of_nonneg hd
    have hbdnat : (b : ℤ) + (d : ℤ) ≤ k := by simpa only [hbcast, hdcast] using hbd
    have hhNat : (k - (b : ℤ) - (d : ℤ)).toNat = h := by
      have he : (h : ℤ) = k - (b : ℤ) - (d : ℤ) := by simpa only [hbcast, hdcast] using hh
      omega
    let v_b := (F ^ b) w
    let z_d := W ((F ^ d) w)
    obtain ⟨⟨hvb0, hvbWeight, hvbRoot⟩, ⟨hzd0, hzdWeight, hzdRoot⟩, _, hnonzero⟩ :=
      (normalized w hwunit hw).2 b d hbdnat
    change form z_d ((F ^ (k - (b : ℤ) - (d : ℤ)).toNat) v_b) ≠ 0 at hnonzero
    rw [hhNat] at hnonzero
    have hvbW : v_b ∈ weightSpace ρ (sourceWeight B) := by
      change v_b ∈ weightSpace ρ
        (Fin.cons (γ 0 - S - (b : ℤ)) (Fin.cons (γ 1 + (b : ℤ)) c)) at hvbWeight
      rw [hbcast, show γ 1 + (B - γ 1) = B by omega] at hvbWeight
      exact hvbWeight
    have hzdW : z_d ∈ weightSpace ρ (targetWeight D) := by
      change z_d ∈ weightSpace ρ
        (Fin.cons (γ 1 + (d : ℤ)) (Fin.cons (γ 0 - S - (d : ℤ)) c)) at hzdWeight
      rw [hdcast, show γ 1 + (D - γ 1) = D by omega] at hzdWeight
      exact hzdWeight
    have hρ := hpoly.isRationalRep
    let _ := hIrred
    obtain ⟨u, hu0, hu, huroot⟩ := htop
    -- Branching multiplicity one applies to each occurring row. Use the full
    -- torus weight plus upper-root equations to identify its vector line.
    have rowScalar (A : ℤ) (hrow : Interlaces γ (leviWeight A)) (x y : V)
        (hx0 : x ≠ 0) (hy0 : y ≠ 0)
        (hx : x ∈ weightSpace ρ (sourceWeight A))
        (hy : y ∈ weightSpace ρ (sourceWeight A))
        (hxroot : ∀ i j : Fin (n + 2), i ≠ 0 → i < j → dE i j x = 0)
        (hyroot : ∀ i j : Fin (n + 2), i ≠ 0 → i < j → dE i j y = 0) :
        ∃ a : ℂ, a ≠ 0 ∧ a • x = y := by
      have htotal : (∑ i, γ i) - (∑ i, leviWeight A i) = omittedWeight A := by
        rw [Fin.sum_univ_succ, Fin.sum_univ_succ (fun i : Fin (n + 1) => γ i.succ),
          Fin.sum_univ_succ (leviWeight A)]
        change γ 0 + (γ 1 + ∑ i : Fin n, γ i.succ.succ) -
          (A + ∑ i : Fin n, c i) =
          γ 0 - (∑ i : Fin n, (c i - γ i.succ.succ)) - (A - γ 1)
        rw [Finset.sum_sub_distrib]
        omega
      obtain ⟨q, _, hq⟩ := branchingLeviHighestLineOfInterlaces hρ hγ hu0 hu huroot
        (leviWeight A) hrow
      simp only [htotal] at hq
      exact scalarOfCommonLine hx0 hy0 ((hq x).mpr ⟨hx, hxroot⟩)
        ((hq y).mpr ⟨hy, hyroot⟩)
    have hvRoot (i j : Fin (n + 2)) (hi : i ≠ 0) (hij : i < j) : dE i j v = 0 := by
      have hj : j ≠ 0 := Fin.pos_iff_ne_zero.mp ((Fin.zero_le i).trans_lt hij)
      obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hi
      obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hj
      exact hv.2 i j (Fin.succ_lt_succ_iff.mp hij)
    obtain ⟨a, ha0, ha⟩ := rowScalar B ((hoccurs B).2.1.mp ⟨v, hv0, hv⟩) v_b v
      hvb0 hv0 hvbW ((hoccurs B).2.2.2.1 v hv) hvbRoot hvRoot
    have hWinj : Function.Injective W := by
      have hleft (x : V) : ρ gW⁻¹ (W x) = x := by
        change ρ gW⁻¹ (ρ gW x) = x
        rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one]
        rfl
      exact Function.LeftInverse.injective hleft
    have hWne {x : V} (hx : x ≠ 0) : W x ≠ 0 := by
      intro he
      apply hx
      apply hWinj
      rwa [map_zero]
    have hWweight {x : V} (hx : x ∈ weightSpace ρ (targetWeight D)) :
        W x ∈ weightSpace ρ (sourceWeight D) := by
      have h := transportWeight ρ (Ne.symm Fin.zero_ne_one) hx
      change W x ∈ weightSpace ρ (targetWeight D ∘ Equiv.swap (1 : Fin (n + 2)) 0) at h
      change W x ∈ weightSpace ρ (Fin.cons D (Fin.cons (omittedWeight D) c) ∘
        Equiv.swap (1 : Fin (n + 2)) 0) at h
      rwa [swapBranchWeight] at h
    have hzdRoot' (i j : Fin (n + 1)) (hij : i < j) :
        dE ((1 : Fin (n + 2)).succAbove i) ((1 : Fin (n + 2)).succAbove j) z_d = 0 := by
      exact hzdRoot _ _ (Fin.succAbove_ne _ _) (Fin.succAbove_ne _ _)
        ((Fin.strictMono_succAbove _) hij)
    obtain ⟨e, he0, he⟩ := rowScalar D ((hoccurs D).2.2.1.mp ⟨z, hz0, hz⟩)
      (W z_d) (W z) (hWne hzd0) (hWne hz0) (hWweight hzdW)
      (hWweight ((hoccurs D).2.2.2.2 z hz))
      (transportHighest hρ hzdRoot') (transportHighest hρ hz.2)
    have hzScale : e • z_d = z := hWinj (by simpa only [map_smul] using he)
    -- Sesquilinearity leaves a nonzero scalar in each slot of (6).
    rw [← ha, ← hzScale, map_smulₛₗ form e z_d, LinearMap.smul_apply,
      map_smul (F ^ h), map_smul]
    change star e * (a * form z_d ((F ^ h) v_b)) ≠ 0
    exact mul_ne_zero (by simpa using he0) (mul_ne_zero ha0 hnonzero))

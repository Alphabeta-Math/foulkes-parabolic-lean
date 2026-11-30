import Mathlib.RingTheory.Nilpotent.Exp
import TauCeti.RepresentationTheory.ClassicalGroups.Weight.Differential
import TauCeti.RepresentationTheory.ClassicalGroups.UnitaryTrick

def AdmissibleBranchingOverlapNonvanishing : Prop :=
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
    let _H := dE 0 0 - dE 1 1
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
    let leviWeight : Int → Fin (n + 1) → Int := fun A => Fin.cons A c
    let isLeviHighest : Fin (n + 2) → Int → V → Prop := fun omitted A v =>
      (∀ i : Fin (n + 1),
        dE (Fin.succAbove omitted i) (Fin.succAbove omitted i) v =
          (Int.cast (leviWeight A i) : Complex) • v) ∧
      (∀ i j : Fin (n + 1), i < j →
        dE (Fin.succAbove omitted i) (Fin.succAbove omitted j) v = 0)
    let occurs : Fin (n + 2) → Int → Prop :=
      fun omitted A => ∃ v : V, v ≠ 0 ∧ isLeviHighest omitted A v
    let omittedWeight : Int → Int := fun A => γ 0 - S - (A - γ 1)
    let sourceWeight : Int → Fin (n + 2) → Int :=
      fun B => Fin.cons (omittedWeight B) (leviWeight B)
    let targetWeight : Int → Fin (n + 2) → Int :=
      fun D => Fin.cons D (Fin.cons (omittedWeight D) c)
    let rootWeight : Fin (n + 2) → Int := Fin.cons (-1) (Fin.cons 1 (fun _ : Fin n => 0))
    let weightShift : Int → Int → Int → Prop := fun B D h =>
      ∀ i : Fin (n + 2), targetWeight D i = sourceWeight B i + h * rootWeight i
    ((gW : Matrix (Fin (n + 2)) (Fin (n + 2)) Complex) =
      1 - Matrix.single 0 0 1 - Matrix.single 1 1 1 + Matrix.single 1 0 1 - Matrix.single 0 1 1) ∧
    W = IsNilpotent.exp F * IsNilpotent.exp (-E) * IsNilpotent.exp F ∧
    (∀ j : Fin n, 2 ≤ index j ∧ index j ≤ bTail j ∧
      aTail j = γ 1 - γ (Fin.succ (Fin.succ j)) + index j) ∧
    (∀ (B D h : Int),
      let b : Int := B - γ 1
      let d : Int := D - γ 1
      (occurs 0 B ∧ occurs 1 D ∧ 0 ≤ h ∧ weightShift B D h) ↔
        (0 ≤ b ∧ 0 ≤ d ∧ b + d ≤ k ∧ h = p - S - b - d)) ∧
    ∀ (B D h : Int) (v z : V),
      v ≠ 0 → z ≠ 0 →
      isLeviHighest 0 B v → isLeviHighest 1 D z →
      0 ≤ h → weightShift B D h →
      form z ((F ^ Int.toNat h) v) ≠ 0

import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.RingTheory.Nilpotent.Exp
import TauCeti.RepresentationTheory.ClassicalGroups.Weight.Differential
import TauCeti.RepresentationTheory.ClassicalGroups.UnitaryTrick

def RootPowerBranchingNonvanishing : Prop :=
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

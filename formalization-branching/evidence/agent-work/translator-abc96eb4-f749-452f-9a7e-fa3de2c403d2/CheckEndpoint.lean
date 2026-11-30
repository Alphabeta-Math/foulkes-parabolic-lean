import Mathlib.RingTheory.Nilpotent.Exp
import TauCeti.RepresentationTheory.ClassicalGroups.Weight.Differential
import TauCeti.RepresentationTheory.ClassicalGroups.UnitaryTrick

example : Prop :=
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
    ∀ (B : V →ₛₗ[starRingEnd Complex] V →ₗ[Complex] Complex),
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
    (∀ j : Fin n, γ (Fin.castSucc (Fin.succ j)) ≥ c j ∧ c j ≥ γ (Fin.succ (Fin.succ j))) →
    let p := γ 0 - γ 1
    let s : Fin n → Int := fun j => c j - γ (Fin.succ (Fin.succ j))
    let S := Finset.sum Finset.univ s
    let k := p - S
    let b : Fin n → Int := fun j => γ 1 - c j + ((j.val : Int) + 2)
    let a : Fin n → Int := fun j => b j + s j
    0 ≤ k →
    let μ : Fin (n + 2) → Int := Fin.cons (γ 0 - S) (Fin.cons (γ 1) c)
    ((gW : Matrix (Fin (n + 2)) (Fin (n + 2)) Complex) =
      1 - Matrix.single 0 0 1 - Matrix.single 1 1 1 + Matrix.single 1 0 1 - Matrix.single 0 1 1) ∧
    W = IsNilpotent.exp F * IsNilpotent.exp (-E) * IsNilpotent.exp F ∧
    (∀ j : Fin n,
      2 ≤ (j.val : Int) + 2 ∧ (j.val : Int) + 2 ≤ b j ∧
        a j = γ 1 - γ (Fin.succ (Fin.succ j)) + ((j.val : Int) + 2)) ∧
    ∃! L : Submodule Complex V,
      Module.finrank Complex L = 1 ∧
      (∀ v : V, v ∈ L ↔ v ∈ TauCeti.weightSpace ρ μ ∧
        ∀ i j : Fin (n + 2), i ≠ 0 → i < j → dE i j v = 0) ∧
      (∃ w : V, w ∈ L ∧ B w w = 1) ∧
      (∀ v : V, v ∈ L → H v = (k : Complex) • v)

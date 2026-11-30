import Mathlib.RingTheory.Nilpotent.Exp
import TauCeti.RepresentationTheory.ClassicalGroups.Weight.Differential
import TauCeti.RepresentationTheory.ClassicalGroups.Branching.Decomposition

def AdmissibleBranchParameters : Prop :=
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
    ∀ (form : V →ₛₗ[starRingEnd Complex] V →ₗ[Complex] Complex),
    (∀ x y : V, form y x = star (form x y)) →
    (∀ x : V, x ≠ 0 → 0 < Complex.re (form x x)) →
    (∀ (u : Matrix.unitaryGroup (Fin (n + 2)) Complex) (x y : V),
      form (ρ (Unitary.toUnits u) x) (ρ (Unitary.toUnits u) y) = form x y) →
    let dE : Fin (n + 2) → Fin (n + 2) → Module.End Complex V :=
      fun i j => TauCeti.IsRationalRep.differential
        (TauCeti.IsPolynomialRep.isRationalRep hpoly) (Matrix.single i j 1)
    (∀ (i j : Fin (n + 2)) (x y : V), form (dE i j x) y = form x (dE j i y)) →
    let axis₀ : Fin (n + 2) := 0
    let axis₁ : Fin (n + 2) := 1
    let F := dE axis₁ axis₀
    let E := dE axis₀ axis₁
    let _H := dE axis₀ axis₀ - dE axis₁ axis₁
    letI : Module Rat (Module.End Complex V) :=
      Module.compHom (Module.End Complex V) (algebraMap Rat Complex)
    let gW : Matrix.GeneralLinearGroup (Fin (n + 2)) Complex :=
      TauCeti.transvectionWeylElement (show axis₁ ≠ axis₀ from Ne.symm Fin.zero_ne_one)
    let W := ρ gW
    ∀ (c : Fin n → Int),
    (∀ j : Fin n, γ (Fin.castSucc (Fin.succ j)) ≥ c j ∧ c j ≥ γ (Fin.succ (Fin.succ j))) →
    let p := γ axis₀ - γ axis₁
    let s : Fin n → Int := fun j => c j - γ (Fin.succ (Fin.succ j))
    let S := Finset.sum Finset.univ s
    let k := p - S
    let bTail : Fin n → Int := fun j => γ axis₁ - c j + (Int.ofNat j.val + 2)
    let aTail : Fin n → Int := fun j => bTail j + s j
    0 ≤ k →
    let leviWeight : Int → Fin (n + 1) → Int := fun A => Fin.cons A c
    let omittedWeight : Int → Int := fun A => γ axis₀ - S - (A - γ axis₁)
    let sourceWeight : Int → Fin (n + 2) → Int :=
      fun B => Fin.cons (omittedWeight B) (leviWeight B)
    let targetWeight : Int → Fin (n + 2) → Int :=
      fun D => Fin.cons D (Fin.cons (omittedWeight D) c)
    let isLeviHighest : Fin (n + 2) → Int → V → Prop := fun omitted A v =>
      (∀ i : Fin (n + 1),
        dE (Fin.succAbove omitted i) (Fin.succAbove omitted i) v =
          (Int.cast (leviWeight A i) : Complex) • v) ∧
      (∀ i j : Fin (n + 1), i < j →
        dE (Fin.succAbove omitted i) (Fin.succAbove omitted j) v = 0)
    let occurs : Fin (n + 2) → Int → Prop :=
      fun omitted A => ∃ v : V, v ≠ 0 ∧ isLeviHighest omitted A v
    let rootWeight : Fin (n + 2) → Int := Fin.cons (-1) (Fin.cons 1 (fun _ : Fin n => 0))
    ((gW : Matrix (Fin (n + 2)) (Fin (n + 2)) Complex) =
      1 - Matrix.single axis₀ axis₀ 1 - Matrix.single axis₁ axis₁ 1 +
        Matrix.single axis₁ axis₀ 1 - Matrix.single axis₀ axis₁ 1) ∧
    W = IsNilpotent.exp F * IsNilpotent.exp (-E) * IsNilpotent.exp F ∧
    (∀ j : Fin n, 2 ≤ Int.ofNat j.val + 2 ∧ Int.ofNat j.val + 2 ≤ bTail j ∧
      aTail j = γ axis₁ - γ (Fin.succ (Fin.succ j)) + (Int.ofNat j.val + 2)) ∧
    (∀ A : Int,
      (TauCeti.Interlaces γ (leviWeight A) ↔ γ axis₁ ≤ A ∧ A ≤ γ axis₀) ∧
      (occurs axis₀ A ↔ TauCeti.Interlaces γ (leviWeight A)) ∧
      (occurs axis₁ A ↔ TauCeti.Interlaces γ (leviWeight A)) ∧
      (∀ v : V, isLeviHighest axis₀ A v → v ∈ TauCeti.weightSpace ρ (sourceWeight A)) ∧
      (∀ v : V, isLeviHighest axis₁ A v → v ∈ TauCeti.weightSpace ρ (targetWeight A))) ∧
    ∀ (B D h : Int),
      let b := B - γ axis₁
      let d := D - γ axis₁
      (occurs axis₀ B ∧ occurs axis₁ D ∧ 0 ≤ h ∧
        ∀ i : Fin (n + 2), targetWeight D i = sourceWeight B i + h * rootWeight i) ↔
      (0 ≤ b ∧ 0 ≤ d ∧ b + d ≤ k ∧ h = p - S - b - d)

#check TauCeti.mem_interlacingWeights
#check TauCeti.nonempty_equiv_rationalWeylRep_comp_glBlockSucc
#check TauCeti.transvectionWeylElement_mul_diagGL_mul_inv
#print axioms TauCeti.mem_interlacingWeights
#print axioms TauCeti.nonempty_equiv_rationalWeylRep_comp_glBlockSucc
#print axioms TauCeti.transvectionWeylElement_mul_diagGL_mul_inv

import Mathlib.LinearAlgebra.UnitaryGroup
import TauCeti.RepresentationTheory.ClassicalGroups.Weight.Differential

def WeylRootPowerOverlapTransfer : Prop :=
  ∀ (n : Nat) (γ : Fin (n + 2) → Int),
    Antitone γ →
    (∀ i : Fin (n + 2), 0 ≤ γ i) →
    ∀ (V : Type*) [AddCommGroup V] [Module Complex V] [Module.Finite Complex V]
      (ρ : Representation Complex (Matrix.GeneralLinearGroup (Fin (n + 2)) Complex) V)
      (hpoly : TauCeti.IsPolynomialRep ρ),
      Representation.IsIrreducible ρ →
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
        let F := dE 1 0
        let E := dE 0 1
        let _H := dE 0 0 - dE 1 1
        let W := ρ (TauCeti.transvectionWeylElement
          (show (1 : Fin (n + 2)) ≠ 0 from Ne.symm Fin.zero_ne_one))
        ∀ (c : Fin n → Int),
          (∀ j : Fin n, γ (Fin.castSucc (Fin.succ j)) ≥ c j ∧
            c j ≥ γ (Fin.succ (Fin.succ j))) →
          let p := γ 0 - γ 1
          let s : Fin n → Int := fun j => c j - γ (Fin.succ (Fin.succ j))
          let S := Finset.sum Finset.univ s
          let k := p - S
          let bTail : Fin n → Int := fun j => γ 1 - c j + (Int.ofNat j.val + 2)
          let _aTail : Fin n → Int := fun j => bTail j + s j
          0 ≤ k →
          let μ : Fin (n + 2) → Int := Fin.cons (γ 0 - S) (Fin.cons (γ 1) c)
          ∀ (w : V),
            B w w = 1 →
            w ∈ TauCeti.weightSpace ρ μ →
            (∀ i j : Fin (n + 2), i ≠ 0 → i < j → dE i j w = 0) →
            ∀ (b d : Nat),
              Int.ofNat b + Int.ofNat d ≤ k →
              let _h := k - Int.ofNat b - Int.ofNat d
              let _v_b := (F ^ b) w
              let z_d := (W * F ^ d) w
              W * F ^ d = (-E) ^ d * W ∧
                B z_d ((F ^ Int.toNat (k - Int.ofNat d)) w) =
                  (-1 : Complex) ^ d * B (W w) ((F ^ Int.toNat k) w)

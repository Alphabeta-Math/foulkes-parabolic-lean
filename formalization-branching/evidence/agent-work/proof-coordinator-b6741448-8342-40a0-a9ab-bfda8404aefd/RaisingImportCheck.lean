import Mathlib.Basic.Complex.Basic
import Mathlib.RepresentationTheory.Irreducible
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Algebra.Lie.Matrix
import Mathlib.Algebra.Lie.Sl2
import TauCeti.RepresentationTheory.ClassicalGroups.Differential.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Transvection

def BranchingRaisingCoefficient : Prop :=
∀ (n : Nat) (V : Type*) [AddCommGroup V] [Module Complex V]
  (ρ : Representation Complex (Matrix.GeneralLinearGroup (Fin (n + 2)) Complex) V)
  (hPolynomial : TauCeti.IsPolynomialRep ρ),
  Representation.IsIrreducible ρ →
  ∀ (γ : Fin (n + 2) → Int) (c : Fin n → Int),
    Antitone γ →
    (∀ i, 0 ≤ γ i) →
    (∀ j : Fin n, γ (Fin.castSucc (Fin.succ j)) ≥ c j ∧
      c j ≥ γ (Fin.succ (Fin.succ j))) →
    let p : Int := γ 0 - γ 1
    let s : Fin n → Int := fun j => c j - γ (Fin.succ (Fin.succ j))
    let S : Int := Finset.sum Finset.univ s
    let k : Int := p - S
    let b : Fin n → Int := fun j =>
      γ 1 - c j + Int.ofNat (Fin.val (Fin.succ (Fin.succ j)))
    let _a : Fin n → Int := fun j => b j + s j
    0 ≤ k →
    let X : Fin (n + 2) → Fin (n + 2) → Module.End Complex V := fun i j =>
      TauCeti.IsRationalRep.differential
        (TauCeti.IsPolynomialRep.isRationalRep hPolynomial) (Matrix.single i j 1)
    let F := X 1 0
    let _E := X 0 1
    let _H := X 0 0 - X 1 1
    let _W := ρ (TauCeti.transvectionWeylElement (A := Complex)
      (show (1 : Fin (n + 2)) ≠ 0 from Fin.succ_ne_zero (0 : Fin (n + 1))))
    ∀ (form : LinearMap (starRingEnd Complex) V (Module.Dual Complex V)),
      (∀ x y : V, star (form y x) = form x y) →
      (∀ x : V, x ≠ 0 → 0 < Complex.re (form x x)) →
      (∀ (u : Matrix.unitaryGroup (Fin (n + 2)) Complex) (x y : V),
        form (ρ (Unitary.toUnits u) x) (ρ (Unitary.toUnits u) y) = form x y) →
      (∀ (i j : Fin (n + 2)) (x y : V), form (X i j x) y = form x (X j i y)) →
      let axis : Fin (n + 2) → Fin (n + 2) := Fin.lastCases 0 Fin.succ
      ∀ (top : V), top ≠ 0 →
        (∀ i : Fin (n + 2), X (axis i) (axis i) top = (γ i : Complex) • top) →
        (∀ i j : Fin (n + 2), i < j → X (axis i) (axis j) top = 0) →
        let μ : Int → Fin (n + 1) → Int := fun B => Fin.cases B c
        let shiftedDiagonal : Fin (n + 1) → Module.End Complex V := fun i =>
          X (Fin.succ i) (Fin.succ i) - (Fin.val i : Complex) • 1
        let lowering : Fin (n + 1) → Module.End Complex V := fun i =>
          Finset.sum (Finset.powerset (Finset.Ioi i)) fun intermediates =>
            let path := Finset.sort intermediates
            let complement := Finset.sort (Finset.Ioi i \ intermediates)
            let rows := List.map Fin.succ path ++ [0]
            let columns := List.map Fin.succ (i :: path)
            List.prod (List.zipWith X rows columns) *
              List.prod (List.map (fun j => shiftedDiagonal i - shiftedDiagonal j) complement)
        let ξ : Int → V := fun B =>
          (List.prod (List.ofFn fun i : Fin (n + 1) =>
            lowering i ^ Int.toNat (γ (Fin.castSucc i) - μ B i))) top
        let A : Int → Int := fun B => (γ 0 - B) *
          Finset.prod (Finset.univ : Finset (Fin (n + 1))) (fun i =>
            B - γ (Fin.succ i) + Int.ofNat (Fin.val (Fin.succ i)))
        (∀ j : Fin n, Int.ofNat (Fin.val (Fin.succ (Fin.succ j))) ≤ b j) ∧
        (∀ B : Int, γ 1 ≤ B → B ≤ γ 0 →
          ξ B ≠ 0 ∧
          (∀ i : Fin (n + 1), X (Fin.succ i) (Fin.succ i) (ξ B) = (μ B i : Complex) • ξ B) ∧
          (∀ i j : Fin (n + 1), i < j → X (Fin.succ i) (Fin.succ j) (ξ B) = 0) ∧
          (B < γ 0 → F (ξ B) = (A B : Complex) • ξ (B + 1))) ∧
        F (ξ (γ 0)) = 0 ∧
        (∀ i j : Fin (n + 1), i < j → Commute (X (Fin.succ i) (Fin.succ j)) F)

#print axioms BranchingRaisingCoefficient

#check @TauCeti.IsPolynomialRep
#check @TauCeti.IsRationalRep.differential
#check @TauCeti.transvectionWeylElement
#check @TauCeti.IsPolynomialRep.isRationalRep
#check @Matrix.single_mul_single_same
#check @Matrix.single_mul_single_of_ne
#check @LieHom.map_lie
#check @List.ofFn_succ
#check @IsSl2Triple.HasPrimitiveVectorWith.lie_e_pow_succ_toEnd_f
#check @IsSl2Triple.HasPrimitiveVectorWith.pow_toEnd_f_ne_zero_of_eq_nat

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Algebra.Lie.Classical
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.LinearAlgebra.UnitaryGroup
import TauCeti.RepresentationTheory.ClassicalGroups.SymmetricPower.Basic

def IrreducibleSuTwoMomentPolynomial : Prop :=
  let L := LieAlgebra.SpecialLinear.sl (Fin 2) Complex
  let SU := Matrix.specialUnitaryGroup (Fin 2) Complex
  let toGL : SU →* Matrix.GeneralLinearGroup (Fin 2) Complex :=
    Unitary.toUnits.comp (Submonoid.inclusion Matrix.specialUnitaryGroup_le_unitaryGroup)
  ∀ (V : Type*) [NormedAddCommGroup V] [NormedSpace Complex V]
    [Module.Finite Complex V] [LieRingModule L V] [LieModule Complex L V]
    (ρ : Representation Complex SU V),
    letI : NormedSpace Real V := NormedSpace.restrictScalars Real Complex V
    let D := LieModule.toEnd Complex L V
    (∀ (A : L), Matrix.conjTranspose (A : Matrix (Fin 2) (Fin 2) Complex) =
        -(A : Matrix (Fin 2) (Fin 2) Complex) →
      ∀ (g : Real → SU),
        (∀ t : Real, (g t : Matrix (Fin 2) (Fin 2) Complex) =
          NormedSpace.exp ((t : Complex) • (A : Matrix (Fin 2) (Fin 2) Complex))) →
        ∀ x : V, HasDerivAt (fun t : Real => ρ (g t) x) (D A x) 0) →
    let E := D (LieAlgebra.SpecialLinear.single (0 : Fin 2) 1 Fin.zero_ne_one 1)
    let F := D (LieAlgebra.SpecialLinear.single (1 : Fin 2) 0 (Ne.symm Fin.zero_ne_one) 1)
    let H := D (LieAlgebra.SpecialLinear.singleSubSingle (0 : Fin 2) 1 1)
    ∀ (B : V →ₛₗ[starRingEnd Complex] V →ₗ[Complex] Complex),
      (∀ x y : V, B y x = star (B x y)) →
      (∀ x : V, x ≠ 0 → 0 < Complex.re (B x x)) →
      (∀ (g : SU) (x y : V), B (ρ g x) (ρ g y) = B x y) →
      (∀ x y : V, B (E x) y = B x (F y)) →
      ∀ (k : Nat) (v : V), H v = (k : Complex) • v →
      ∀ (r : Nat),
        let d := k + 2 * r
        let σ := (TauCeti.symPowerRep Complex 2 d).comp toGL
        let u := SymmetricPower.tprod Complex (fun i : Fin d =>
          Pi.basisFun Complex (Fin 2) (if i.val < k + r then 0 else 1))
        ∀ (ι : Representation.IntertwiningMap σ ρ), Function.Injective ι →
        ∀ (a : Complex),
          (∀ y : SymmetricPower Complex (Fin d) (Fin 2 → Complex),
            B (v - a • ι u) (ι y) = 0) →
          let z : Polynomial Complex := Polynomial.X
          let normalizedMomentPolynomial :=
            Finset.sum (Finset.range (k + r + 1)) (fun ℓ =>
              Polynomial.C (((Nat.choose (k + r) ℓ : Complex) *
                (Nat.choose (r + ℓ) ℓ : Complex))) * z ^ ℓ)
          normalizedMomentPolynomial =
            Finset.sum (Finset.range (r + 1)) (fun t =>
              Polynomial.C (((Nat.choose (k + r) t : Complex) *
                (Nat.choose r t : Complex))) * z ^ t * (1 + z) ^ (k + r - t))

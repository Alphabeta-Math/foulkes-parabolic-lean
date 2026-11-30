import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.RepresentationTheory.Rep.Basic
import Mathlib.RingTheory.Nilpotent.Exp
import TauCeti.Algebra.Lie.Sl2.Basic

def SuTwoMomentIdentity : Prop :=
  let L := LieAlgebra.SpecialLinear.sl (Fin 2) Complex
  let SU := Matrix.specialUnitaryGroup (Fin 2) Complex
  ∀ (V : Type*) [NormedAddCommGroup V] [InnerProductSpace Complex V]
    [LieRingModule L V] [LieModule Complex L V] [Module.Finite Complex V],
    let D := LieModule.toEnd Complex L V
    let E := D (TauCeti.slFinTwoBasis Complex 0)
    let F := D (TauCeti.slFinTwoBasis Complex 1)
    let H := D (TauCeti.slFinTwoBasis Complex 2)
    letI : Module Rat (Module.End Complex V) :=
      Module.compHom (Module.End Complex V) (algebraMap Rat Complex)
    let W : Module.End Complex V :=
      IsNilpotent.exp F * IsNilpotent.exp (-E) * IsNilpotent.exp F
    ∀ (ρ : Representation Complex SU V),
      (∀ (A : L) (g : Real → SU), g 0 = 1 →
        (∀ i j : Fin 2, HasDerivAt (fun t => (g t).val i j) (A.val i j) 0) →
        ∀ x : V, HasDerivAt (fun t => ρ (g t) x) (D A x) 0) →
      (∀ (g : SU) (x y : V), Inner.inner Complex (ρ g x) (ρ g y) = Inner.inner Complex x y) →
      (∀ x y : V, Inner.inner Complex (E x) y = Inner.inner Complex x (F y)) →
      ∀ (k : Nat) (v : V), H v = (k : Complex) • v →
      let G : Polynomial Complex :=
        Finset.sum (Finset.range (Module.finrank Complex V)) (fun ℓ =>
          Polynomial.C ((Complex.ofReal (‖(F ^ ℓ) v‖ ^ 2)) / (Nat.factorial ℓ : Complex) ^ 2) *
            Polynomial.X ^ ℓ)
      Inner.inner Complex (W v) ((F ^ k) v) =
        Polynomial.eval (-1) (Nat.iterate Polynomial.derivative k G)

#check SuTwoMomentIdentity
#print axioms SuTwoMomentIdentity

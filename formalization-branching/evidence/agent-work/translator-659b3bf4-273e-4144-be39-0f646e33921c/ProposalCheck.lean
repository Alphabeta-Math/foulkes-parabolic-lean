import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.RingTheory.Nilpotent.Exp
import Mathlib.Data.Nat.Factorial.Basic
import TauCeti.Algebra.Lie.Sl2.Classification

#check TauCeti.slFinTwoBasis_zero
#check TauCeti.slFinTwoBasis_one
#check TauCeti.slFinTwoBasis_two
#check TauCeti.Sl2Std.lower_basis
#check TauCeti.Sl2Std.raise_basis
#check IsNilpotent.exp
#check HasDerivAt
#check LieModuleEquiv
#check inner
#check Inner.inner
#check Norm.norm
#check Nat.ascFactorial_succ
#check Nat.descFactorial_succ

#check Module.compHom
#check Module.End.commute_exp_left_of_commute
#check TauCeti.Sl2Std.existsUnique_nonempty_lieModuleEquiv
#print axioms TauCeti.Sl2Std.existsUnique_nonempty_lieModuleEquiv
#print axioms TauCeti.Sl2Std.lower_basis
#print axioms TauCeti.Sl2Std.raise_basis
#print axioms IsNilpotent.exp_eq_sum


noncomputable def RisingFactorial : ∀ (R : Type*) [Semiring R], Nat → Polynomial R := @ascPochhammer

example (n ℓ : Nat) :
    Polynomial.eval (n : Real) (RisingFactorial Real ℓ) = (Nat.ascFactorial n ℓ : Real) :=
  ascPochhammer_nat_eq_natCast_ascFactorial Real n ℓ

#check (
let L := LieAlgebra.SpecialLinear.sl (Fin 2) Complex
let SU := Matrix.specialUnitaryGroup (Fin 2) Complex
∀ (V : Type*) [NormedAddCommGroup V] [InnerProductSpace Complex V]
  [LieRingModule L V] [LieModule Complex L V] [FiniteDimensional Complex V],
  let D := LieModule.toEnd Complex L V
  let E := D (TauCeti.slFinTwoBasis Complex 0)
  let F := D (TauCeti.slFinTwoBasis Complex 1)
  let H := D (TauCeti.slFinTwoBasis Complex 2)
  letI : Module Rat (Module.End Complex V) :=
    Module.compHom (Module.End Complex V) (algebraMap Rat Complex)
  let W : Module.End Complex V := IsNilpotent.exp F * IsNilpotent.exp (-E) * IsNilpotent.exp F
  ∀ (ρ : SU →* Module.End Complex V),
    (∀ (X : L) (g : Real → SU), g 0 = 1 →
      (∀ i j : Fin 2, HasDerivAt (fun t => (g t).val i j) (X.val i j) 0) →
      ∀ x : V, HasDerivAt (fun t => ρ (g t) x) (D X x) 0) →
    (∀ (g : SU) (x y : V),
      Inner.inner Complex (ρ g x) (ρ g y) = Inner.inner Complex x y) →
    (∀ x y : V, Inner.inner Complex (E x) y = Inner.inner Complex x (F y)) →
    ∀ (S : LieSubmodule Complex L V), LieModule.IsIrreducible Complex L S →
      ∀ (k : Nat) (v : S), v ≠ 0 → H (v : V) = (k : Complex) • (v : V) →
        ∃ (r : Nat) (e : LieModuleEquiv Complex L (TauCeti.Sl2Std Complex (k + 2 * r)) S)
          (c : Complex),
          let u : V := (e (TauCeti.Sl2Std.basis Complex (k + 2 * r)
            ⟨r, by omega⟩) : S)
          (v : V) = c • u ∧
          (∀ ℓ : Nat, ‖(F ^ ℓ) u‖ ^ 2 / ‖u‖ ^ 2 =
            (Nat.descFactorial (k + r) ℓ : Real) *
              Polynomial.eval ((r + 1 : Nat) : Real) (RisingFactorial Real ℓ)) ∧
          Inner.inner Complex (W u) ((F ^ k) u) / Complex.ofReal (‖u‖ ^ 2) =
            (-1 : Complex) ^ r * ((Nat.factorial (k + r) : Complex) / (Nat.factorial r : Complex))
  : Prop)

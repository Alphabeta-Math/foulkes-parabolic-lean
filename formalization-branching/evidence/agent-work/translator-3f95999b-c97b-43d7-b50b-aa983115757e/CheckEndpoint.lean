import Mathlib.RingTheory.Nilpotent.Exp
import Mathlib.RingTheory.Polynomial.Pochhammer
import TauCeti.RepresentationTheory.ClassicalGroups.Weight.Differential
import TauCeti.RepresentationTheory.ClassicalGroups.UnitaryTrick

noncomputable def RisingFactorial : (∀ (R : Type*) [Semiring R], Nat → Polynomial R) := @ascPochhammer

noncomputable def RootStringNormMoments : Prop :=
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
  let p : Int := γ 0 - γ 1
  let s : Fin n → Int := fun j => c j - γ (Fin.succ (Fin.succ j))
  let S : Int := Finset.sum Finset.univ s
  let k : Int := p - S
  let b : Fin n → Int := fun j => γ 1 - c j + (Int.ofNat j.val + 2)
  let a : Fin n → Int := fun j => b j + s j
  0 ≤ k →
  let μ : Fin (n + 2) → Int := Fin.cons (γ 0 - S) (Fin.cons (γ 1) c)
  ∀ (w : V),
  form w w = 1 →
  w ∈ TauCeti.weightSpace ρ μ →
  (∀ i j : Fin (n + 2), i ≠ 0 → i < j → dE i j w = 0) →
  let rise : Int → Nat → Real :=
    fun x ℓ => Polynomial.eval (x : Real) (RisingFactorial Real ℓ)
  let moment : Nat → Real := fun ℓ =>
    Complex.re (form ((F ^ ℓ) w) ((F ^ ℓ) w))
  (∀ ℓ : Nat, Int.ofNat ℓ ≤ p →
    moment ℓ =
      (Nat.descFactorial (Int.toNat p) ℓ : Real) * (Nat.factorial ℓ : Real) *
        Finset.prod Finset.univ (fun j : Fin n => rise (a j) ℓ / rise (b j) ℓ) ∧
    0 < moment ℓ ∧
    ∀ j : Fin n, 0 < rise (a j) ℓ ∧ 0 < rise (b j) ℓ) ∧
  (F ^ (Int.toNat p + 1)) w = 0 ∧
  (∀ r t : Nat, Int.ofNat r + Int.ofNat t ≤ k → (F ^ r) w ≠ 0) ∧
  (∀ B : Int, γ 1 ≤ B → B ≤ γ 0 →
    0 ≤ γ 0 - B ∧
    (∀ i : Fin (n + 1), 0 ≤ B - γ (Fin.succ i) + Int.ofNat i.val) ∧
    (∀ j : Fin n, 0 ≤ B - c j + (Int.ofNat j.val + 1))) ∧
  (∀ j : Fin n,
    2 ≤ Int.ofNat j.val + 2 ∧ Int.ofNat j.val + 2 ≤ b j ∧
      a j = γ 1 - γ (Fin.succ (Fin.succ j)) + (Int.ofNat j.val + 2)) ∧
  H w = (k : Complex) • w ∧
  ((gW : Matrix (Fin (n + 2)) (Fin (n + 2)) Complex) =
    1 - Matrix.single 0 0 1 - Matrix.single 1 1 1 + Matrix.single 1 0 1 - Matrix.single 0 1 1) ∧
  W = IsNilpotent.exp F * IsNilpotent.exp (-E) * IsNilpotent.exp F

example (x ℓ : Nat) :
    Polynomial.eval (x : Real) (RisingFactorial Real ℓ) = (Nat.ascFactorial x ℓ : Real) :=
  (Nat.cast_ascFactorial Real x ℓ).symm

#check Nat.ascFactorial_succ
#check Nat.descFactorial_succ
#check Nat.ascFactorial_mul_ascFactorial
#check Nat.ascFactorial_pos
#print axioms RisingFactorial
#print axioms RootStringNormMoments

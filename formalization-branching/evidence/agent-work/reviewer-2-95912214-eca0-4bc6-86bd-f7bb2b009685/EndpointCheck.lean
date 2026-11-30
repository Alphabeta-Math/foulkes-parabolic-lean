import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.RingTheory.Nilpotent.Exp
import TauCeti.RepresentationTheory.ClassicalGroups.Weight.Differential
import TauCeti.RepresentationTheory.ClassicalGroups.UnitaryTrick

def ReviewedEndpoint : Prop :=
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
  let _H := dE 0 0 - dE 1 1
  let gW : Matrix.GeneralLinearGroup (Fin (n + 2)) Complex :=
    TauCeti.transvectionWeylElement (show (1 : Fin (n + 2)) ≠ 0 from Ne.symm Fin.zero_ne_one)
  let _W := ρ gW
  let _weylWord := IsNilpotent.exp F * IsNilpotent.exp (-E) * IsNilpotent.exp F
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
  let K := Int.toNat k
  let P := Int.toNat p
  let T := Int.toNat S
  let rise : Int → Nat → Complex :=
    fun x ℓ => (Nat.ascFactorial (Int.toNat x) ℓ : Complex)
  let normSq : V → Real := fun v => Complex.re (form v v)
  let G : Polynomial Complex :=
    Finset.sum (Finset.range (P + 1)) (fun ℓ =>
      Polynomial.C (Complex.ofReal (normSq ((F ^ ℓ) w)) / (Nat.factorial ℓ : Complex) ^ 2) *
        Polynomial.X ^ ℓ)
  Polynomial.eval (-1) (Nat.iterate Polynomial.derivative K G) =
    (Nat.descFactorial P K : Complex) *
      Finset.prod Finset.univ (fun j : Fin n => rise (a j) K / rise (b j) K) *
      Finset.sum (Finset.range (T + 1)) (fun ℓ =>
        (-1 : Complex) ^ ℓ * (Nat.choose T ℓ : Complex) *
          Finset.prod Finset.univ (fun j : Fin n =>
            rise (a j + k) ℓ / rise (b j + k) ℓ))

#check ReviewedEndpoint

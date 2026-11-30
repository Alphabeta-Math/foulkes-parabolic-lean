import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.RingTheory.Polynomial.Pochhammer

noncomputable def RisingFactorial :
    ∀ (R : Type*) [Semiring R], Nat → Polynomial R :=
  @ascPochhammer

def RisingFactorialRatioPolynomial : Prop :=
∀ (n : Nat) (γ : Fin (n + 2) → Int) (c : Fin n → Int),
  Antitone γ →
  (∀ i : Fin (n + 2), 0 ≤ γ i) →
  (∀ j : Fin n, γ (Fin.castSucc (Fin.succ j)) ≥ c j ∧
    c j ≥ γ (Fin.succ (Fin.succ j))) →
  let index : Fin n → Int := fun j => Int.ofNat (Fin.val (Fin.succ (Fin.succ j)))
  let p : Int := γ 0 - γ 1
  let s : Fin n → Int := fun j => c j - γ (Fin.succ (Fin.succ j))
  let S : Int := Finset.sum Finset.univ s
  let k : Int := p - S
  let b : Fin n → Int := fun j => γ 1 - c j + index j
  let a : Fin n → Int := fun j => b j + s j
  0 ≤ k →
  let base : Fin n → Nat := fun j => Int.toNat (b j + k)
  let D : Fin n → Complex := fun j => (Nat.ascFactorial (base j) (Int.toNat (s j)) : Complex)
  let ratio : Fin n → Nat → Complex := fun j ℓ =>
    (Nat.ascFactorial (Int.toNat (a j + k)) ℓ : Complex) /
      (Nat.ascFactorial (base j) ℓ : Complex)
  let Q : Polynomial Complex :=
    Polynomial.C (1 / Finset.prod Finset.univ D) *
      Finset.prod Finset.univ (fun j =>
        Polynomial.comp (RisingFactorial Complex (Int.toNat (s j)))
          (Polynomial.X + Polynomial.C (base j : Complex)))
  (∀ j : Fin n, 2 ≤ index j ∧ index j ≤ b j ∧
    a j = γ 1 - γ (Fin.succ (Fin.succ j)) + index j) ∧
  (∀ (j : Fin n) (ℓ : Nat),
    ratio j ℓ = (Nat.ascFactorial (base j + ℓ) (Int.toNat (s j)) : Complex) / D j) ∧
  (∀ ℓ : Nat, Polynomial.eval (ℓ : Complex) Q =
    Finset.prod Finset.univ (fun j => ratio j ℓ)) ∧
  Polynomial.degree Q = (Int.toNat S : WithBot Nat) ∧
  Polynomial.leadingCoeff Q = 1 / Finset.prod Finset.univ D

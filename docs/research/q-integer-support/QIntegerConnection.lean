import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic

set_option maxHeartbeats 1000000

example :
let qInteger : Nat → Polynomial Rat :=
  fun s => Finset.sum (Finset.range s) (fun j => (Polynomial.X : Polynomial Rat) ^ j)
∀ L M : Nat,
  qInteger (L + 1) * qInteger (M + 1) =
    Finset.sum (Finset.Icc 0 (Nat.min L M))
      (fun i => (Polynomial.X : Polynomial Rat) ^ i * qInteger (L + M - 2 * i + 1)) := by
  let q : Polynomial Rat := Polynomial.X
  let Q : Nat → Polynomial Rat := fun s => ∑ j ∈ Finset.range s, q ^ j
  change ∀ L M, Q (L + 1) * Q (M + 1) =
    ∑ i ∈ Finset.Icc 0 (min L M), q ^ i * Q (L + M - 2 * i + 1)
  have hgeom (s : Nat) : Q s * (1 - q) = 1 - q ^ s := geom_sum_mul_neg q s
  have ht : (1 - q) ^ 2 ≠ 0 := by
    apply pow_ne_zero
    intro h
    have hc := congrArg (fun P : Polynomial Rat => P.coeff 1) h
    norm_num [q, Polynomial.coeff_one, Polynomial.coeff_X] at hc
  have hrec (L M : Nat) : Q (L + 2) * Q (M + 2) =
      Q (L + M + 3) + q * (Q (L + 1) * Q (M + 1)) := by
    apply mul_right_cancel₀ ht
    calc
      Q (L + 2) * Q (M + 2) * (1 - q)^2 =
          (Q (L + 2) * (1-q)) * (Q (M + 2) * (1-q)) := by ring
      _ = (1-q^(L+2))*(1-q^(M+2)) := by rw [hgeom, hgeom]
      _ = (1-q^(L+M+3))*(1-q) + q*(1-q^(L+1))*(1-q^(M+1)) := by
        simp only [pow_add, pow_succ]
        ring
      _ = (Q (L+M+3) + q*(Q (L+1)*Q (M+1)))*(1-q)^2 := by
        rw [← hgeom, ← hgeom, ← hgeom]
        ring
  have hQone : Q 1 = 1 := by simp [Q]
  intro L
  induction L with
  | zero => intro M; simp [hQone]
  | succ L ih =>
    intro M
    cases M with
    | zero => simp [hQone]
    | succ M =>
      rw [show L+1+1=L+2 by omega, show M+1+1=M+2 by omega, hrec]
      rw [show min (L+1) (M+1) = min L M + 1 by omega]
      rw [← Nat.range_succ_eq_Icc_zero, Finset.sum_range_succ']
      simp only [pow_zero, Nat.mul_zero, Nat.sub_zero, one_mul]
      have he : L + 1 + (M + 1) + 1 = L+M+3 := by omega
      rw [he, add_comm (∑ k ∈ Finset.range (min L M + 1), _) _]
      congr 1
      rw [ih M, ← Nat.range_succ_eq_Icc_zero, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      have hb : i ≤ min L M := by simpa using Finset.mem_range.mp hi
      have he : L+1+(M+1)-2*(i+1)+1 = L+M-2*i+1 := by omega
      rw [he, pow_succ]
      ring

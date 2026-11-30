import TauCeti.RepresentationTheory.Symmetric.FrobeniusCharacteristic
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Bialternant
import TauCeti.RepresentationTheory.Induction.Permutation
import TauCeti.RepresentationTheory.Induction.FiniteDimensional.Adjunction
import TauCeti.GroupTheory.Perm.WreathProduct.Basic
import FoulkesThreeRow.GaussianRectangleEnumeration

set_option maxHeartbeats 2000000

theorem QIntegerProductDecomposition : (
let qInteger : Nat → Polynomial Rat :=
  fun s => Finset.sum (Finset.range s) (fun j => (Polynomial.X : Polynomial Rat) ^ j)
∀ L M : Nat,
  qInteger (L + 1) * qInteger (M + 1) =
    Finset.sum (Finset.Icc 0 (Nat.min L M))
      (fun i => (Polynomial.X : Polynomial Rat) ^ i * qInteger (L + M - 2 * i + 1))
) :=
(by
  intro qInteger L M
  -- In §4, Corollary 6, the article proves this identity by coefficient counting.
  -- Multiplying by 1 - X gives a telescoping proof inside the same polynomial ring.
  let x : Polynomial Rat := Polynomial.X
  have geom (n : Nat) : qInteger n * (1 - x) = 1 - x ^ n :=
    geom_sum_mul_neg x n
  have factor_ne : 1 - x ≠ 0 := by
    apply sub_ne_zero.mpr
    simpa only [Polynomial.C_1] using (Polynomial.X_ne_C (1 : Rat)).symm
  have ordered (A B : Nat) (hAB : A ≤ B) :
      qInteger (A + 1) * qInteger (B + 1) =
        ∑ i ∈ Finset.Icc 0 A, x ^ i * qInteger (A + B - 2 * i + 1) := by
    have interval_eq : Finset.Icc 0 A = Finset.range (A + 1) := by
      ext i
      simp only [Finset.mem_Icc, Finset.mem_range]
      omega
    -- Reflect i about A. The interval condition makes the natural subtraction exact.
    have reflect :
        (∑ i ∈ Finset.Icc 0 A, x ^ (A + B + 1 - i)) =
          ∑ j ∈ Finset.Icc 0 A, x ^ (j + (B + 1)) := by
      refine Finset.sum_bij (fun i _ => A - i) ?_ ?_ ?_ ?_
      · intro i hi
        exact Finset.mem_Icc.mpr ⟨Nat.zero_le _, Nat.sub_le _ _⟩
      · intro i hi j hj hij
        have hiA := (Finset.mem_Icc.mp hi).2
        have hjA := (Finset.mem_Icc.mp hj).2
        omega
      · intro j hj
        have hjA := (Finset.mem_Icc.mp hj).2
        exact ⟨A - j, Finset.mem_Icc.mpr ⟨Nat.zero_le _, Nat.sub_le _ _⟩, by omega⟩
      · intro i hi
        have hiA := (Finset.mem_Icc.mp hi).2
        congr 1
        omega
    apply mul_right_cancel₀ factor_ne
    calc
      (qInteger (A + 1) * qInteger (B + 1)) * (1 - x) =
          qInteger (A + 1) * (1 - x ^ (B + 1)) := by
            rw [mul_assoc, geom]
      _ = (∑ i ∈ Finset.Icc 0 A, x ^ i) -
          ∑ j ∈ Finset.Icc 0 A, x ^ (j + (B + 1)) := by
            rw [mul_sub, mul_one]
            change (∑ i ∈ Finset.range (A + 1), x ^ i) -
              (∑ i ∈ Finset.range (A + 1), x ^ i) * x ^ (B + 1) = _
            rw [← interval_eq, Finset.sum_mul]
            simp only [pow_add]
      _ = (∑ i ∈ Finset.Icc 0 A, x ^ i * qInteger (A + B - 2 * i + 1)) *
          (1 - x) := by
            rw [Finset.sum_mul, ← reflect, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl ?_
            intro i hi
            have hiA := (Finset.mem_Icc.mp hi).2
            have exponent : i + (A + B - 2 * i + 1) = A + B + 1 - i := by omega
            rw [mul_assoc, geom, mul_sub, mul_one, ← pow_add, exponent]
  rcases le_total L M with h | h
  · simpa only [Nat.min_eq_left h] using ordered L M h
  · simpa only [Nat.min_eq_right h, Nat.add_comm M L,
      mul_comm (qInteger (M + 1)) (qInteger (L + 1))] using ordered M L h)

#print axioms QIntegerProductDecomposition

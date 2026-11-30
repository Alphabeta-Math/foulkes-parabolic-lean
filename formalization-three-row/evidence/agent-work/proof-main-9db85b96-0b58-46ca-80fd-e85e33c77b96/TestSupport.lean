import TauCeti.RepresentationTheory.Symmetric.FrobeniusCharacteristic
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Bialternant
import TauCeti.RepresentationTheory.Induction.Permutation
import TauCeti.RepresentationTheory.Induction.FiniteDimensional.Adjunction
import TauCeti.GroupTheory.Perm.WreathProduct.Basic
import FoulkesThreeRow.RepeatedThirdWeightCorrection
import FoulkesThreeRow.LowThirdWeightFormulas
import FoulkesThreeRow.SixTermWeylExpansion
import FoulkesThreeRow.UnorderedIntersectionTripleWeights
namespace FoulkesRepeatedWeightCounterexampleProof

open scoped BigOperators

private noncomputable def gaussianInt : Nat → Nat → Polynomial Int :=
  Nat.rec (motive := fun _ => Nat → Polynomial Int)
    (fun
      | 0 => 1
      | _ + 1 => 0)
    (fun _ previous => fun
      | 0 => 1
      | k + 1 => previous k + (Polynomial.X : Polynomial Int) ^ (k + 1) * previous (k + 1))

private def gaussianCoeff : Nat → Nat → Nat → Int
  | 0, 0, d => if d = 0 then 1 else 0
  | 0, _ + 1, _ => 0
  | _ + 1, 0, d => if d = 0 then 1 else 0
  | n + 1, k + 1, d =>
    gaussianCoeff n k d +
      if k + 1 ≤ d then gaussianCoeff n (k + 1) (d - (k + 1)) else 0

-- Take the coefficient of the q-Pascal recurrence before substituting any parameters.
private theorem coeff_gaussianInt (n k d : Nat) :
    (gaussianInt n k).coeff d = gaussianCoeff n k d := by
  induction n generalizing k d with
  | zero =>
    cases k with
    | zero => simp [gaussianInt, gaussianCoeff, Polynomial.coeff_one, eq_comm]
    | succ k => simp [gaussianInt, gaussianCoeff]
  | succ n ih =>
    cases k with
    | zero => simp [gaussianInt, gaussianCoeff, Polynomial.coeff_one, eq_comm]
    | succ k =>
      change (gaussianInt n k + (Polynomial.X : Polynomial Int) ^ (k + 1) *
        gaussianInt n (k + 1)).coeff d = _
      rw [Polynomial.coeff_add, Polynomial.coeff_X_pow_mul', ih, gaussianCoeff]
      by_cases h : k + 1 ≤ d <;> simp [h, ih]

private noncomputable def gaussian (n k : Nat) : Polynomial Rat :=
  Polynomial.map (Int.castRingHom Rat) (gaussianInt n k)

private noncomputable def qInteger (n : Nat) : Polynomial Rat :=
  ∑ j ∈ Finset.range n, Polynomial.X ^ j

private theorem coeff_gaussian (n k d : Nat) :
    (gaussian n k).coeff d = (gaussianCoeff n k d : Rat) := by
  rw [gaussian, Polynomial.coeff_map, coeff_gaussianInt]
  rfl

private theorem coeff_product {R : Type*} [Semiring R] (p t : Polynomial R) (d : Nat) :
    (p * t).coeff d = ∑ j ∈ Finset.range (d + 1), p.coeff j * t.coeff (d - j) := by
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

private theorem coeff_weight [Semiring R] {n s : Nat} (hs : s ≤ n) (w : Nat → R) :
    (∑ j ∈ Finset.range (n + 1), Polynomial.monomial j (w j)).coeff s = w s := by
  classical
  rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single s]
  · exact Polynomial.coeff_monomial_same _ _
  · intro j _ h
    rw [Polynomial.coeff_monomial_of_ne _ h]
  · intro h
    exact (h (Finset.mem_range.mpr (Nat.lt_succ_of_le hs))).elim

private theorem weight_table :
    ((qInteger 3 * gaussian 7 3 + gaussian 5 2 * gaussian 6 2).coeff 3 = 14) ∧
    ((qInteger 4 * gaussian 7 3).coeff 4 = 10) ∧
    ((qInteger 3 * gaussian 7 3 + gaussian 5 2 * gaussian 6 2).coeff 2 = 9) ∧
    ((gaussian 8 4).coeff 4 = 5) ∧
    ((qInteger 4 * gaussian 7 3).coeff 2 = 4) ∧
    ((gaussian 8 4).coeff 3 = 3) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [coeff_product, coeff_gaussian, gaussianCoeff, qInteger, Polynomial.finsetSum_coeff,
      Polynomial.coeff_X_pow, Finset.sum_range_succ]

private theorem printed_coefficient :
    let q : Polynomial Rat := Polynomial.X
    (gaussian 6 4 * (q * (1 + q ^ 2) * (1 - q ^ 2 + q - q ^ 4)) +
      gaussian 7 4 * (q ^ 5 - 1) + (1 - q) * gaussian 8 4).coeff 4 = 3 := by
  dsimp only
  norm_num [coeff_product, coeff_gaussian, gaussianCoeff, Polynomial.coeff_X_pow,
    Finset.sum_range_succ]

private theorem corrected_coefficient :
    let q : Polynomial Rat := Polynomial.X
    ((q - q ^ 2) * (qInteger 3 * gaussian 7 3 + gaussian 5 2 * gaussian 6 2) +
      (q ^ 2 - 1) * (qInteger 4 * gaussian 7 3) + (1 - q) * gaussian 8 4).coeff 4 = 1 := by
  dsimp only
  obtain ⟨h23, h14, h22, h04, h12, h03⟩ := weight_table
  rw [sub_mul, sub_mul, sub_mul]
  rw [show (Polynomial.X : Polynomial Rat) = Polynomial.X ^ 1 by simp]
  -- Rewrite the shifts explicitly, preserving the already checked coefficient values.
  simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow_mul',
    one_mul]
  norm_num [h23, h14, h22, h04, h12, h03]

end FoulkesRepeatedWeightCounterexampleProof

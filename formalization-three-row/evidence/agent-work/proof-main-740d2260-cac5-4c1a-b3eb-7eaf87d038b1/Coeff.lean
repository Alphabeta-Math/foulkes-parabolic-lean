namespace GaussianRectangleProof
open Polynomial

private theorem coeff_rectangle (b a n : ℕ) :
    (qbinom (a + b) b).coeff n = ((rect b a n).card : ℤ) := by
  induction a generalizing b n with
  | zero =>
    rw [Nat.zero_add, qbinom_self, card_rect_thin _ _ _ (Or.inr rfl)]
    by_cases hn : n = 0 <;> simp [coeff_one, hn]
  | succ a iha =>
    induction b generalizing n with
    | zero =>
      rw [qbinom, card_rect_thin _ _ _ (Or.inl rfl)]
      by_cases hn : n = 0 <;> simp [coeff_one, hn]
    | succ b ihb =>
      have hpascal : qbinom ((a + 1) + (b + 1)) (b + 1) =
          qbinom ((a + 1) + b) b +
            (X : Polynomial ℤ) ^ (b + 1) * qbinom (a + (b + 1)) (b + 1) := by
        rw [show (a + 1) + (b + 1) = ((a + 1) + b) + 1 by omega, qbinom]
        exact congrArg (fun z => qbinom ((a + 1) + b) b +
          (X : Polynomial ℤ) ^ (b + 1) * qbinom z (b + 1)) (by omega)
      rw [hpascal, coeff_add, Polynomial.coeff_X_pow_mul', ihb, iha, card_rect_succ]
      by_cases hn : b + 1 ≤ n <;> simp [hn]

private theorem rational_coeff_rectangle (b a n : ℕ) :
    AddMonoidAlgebra.coeff (Polynomial.map (Int.castRingHom ℚ) (qbinom (a + b) b)) n =
      ((rect b a n).card : ℚ) := by
  rw [Polynomial.coeff_map, coeff_rectangle]
  norm_cast

private theorem endpoint_proof :
    (∀ u v : ℕ, v ≤ u →
      liftZ (qbinom u v) =
        ∏ i ∈ Finset.Icc 1 v, (1 - q ^ (u - v + i)) / (1 - q ^ i)) ∧
    (∀ b a n : ℕ,
      AddMonoidAlgebra.coeff
        (Polynomial.map (Int.castRingHom ℚ) (qbinom (a + b) b)) n =
        ((rect b a n).card : ℚ)) :=
  ⟨product_formula, rational_coeff_rectangle⟩

end GaussianRectangleProof

private theorem thirdWeightFiniteSumCoeff (N k : Nat) (w : Nat → Complex) :
    (Finset.sum (Finset.range (N + 1)) (fun j => Polynomial.monomial j (w j))).coeff k =
      if k < N + 1 then w k else 0 := by
  rw [← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial_apply,
    Finset.sum_ite_eq', Finset.mem_range]

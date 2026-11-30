/-- The coefficient identity in the proof of Lemma 2, with the dependence
on the representation confined to the article theorem's wrapper. -/
theorem irreducibleSuTwoMomentPolynomial_eq (k r : Nat) :
    (∑ ℓ ∈ Finset.range (k + r + 1),
      Polynomial.C (((k + r).choose ℓ : Complex) * ((r + ℓ).choose ℓ : Complex)) *
        Polynomial.X ^ ℓ) =
    ∑ t ∈ Finset.range (r + 1),
      Polynomial.C (((k + r).choose t : Complex) * (r.choose t : Complex)) *
        Polynomial.X ^ t * (1 + Polynomial.X) ^ (k + r - t) := by
  let n := k + r
  change (∑ ℓ ∈ Finset.range (n + 1), _) = ∑ t ∈ Finset.range (r + 1), _
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro ℓ
  simp only [Polynomial.finsetSum_coeff]
  have leftCoeff :
      (∑ i ∈ Finset.range (n + 1),
        (Polynomial.C ((n.choose i : Complex) * ((r + i).choose i : Complex)) *
          Polynomial.X ^ i).coeff ℓ) =
      (n.choose ℓ : Complex) * ((r + ℓ).choose ℓ : Complex) := by
    simp only [Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single ℓ]
    · rw [ite_eq_left rfl]
    · intro i _ hi
      rw [ite_eq_right (Ne.symm hi)]
    · intro h
      have hn : n < ℓ := by simpa only [Finset.mem_range, Nat.lt_succ_iff, not_le] using h
      simp [Nat.choose_eq_zero_of_lt hn]
  have rightCoeff (t : Nat) :
      (Polynomial.C ((n.choose t : Complex) * (r.choose t : Complex)) *
        Polynomial.X ^ t * (1 + Polynomial.X) ^ (n - t)).coeff ℓ =
      (n.choose ℓ : Complex) * ((r.choose t : Complex) * (ℓ.choose t : Complex)) := by
    rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
    by_cases ht : t ≤ ℓ
    · rw [ite_eq_left ht, Polynomial.coeff_one_add_X_pow]
      have hchoose :
          (n.choose t : Complex) * ((n - t).choose (ℓ - t) : Complex) =
            (n.choose ℓ : Complex) * (ℓ.choose t : Complex) := by
        simpa only [Nat.cast_mul] using
          congrArg (fun a : Nat => (a : Complex)) (Nat.choose_mul (n := n) ht).symm
      calc
        _ = ((n.choose t : Complex) * ((n - t).choose (ℓ - t) : Complex)) *
              (r.choose t : Complex) := by ac_rfl
        _ = _ := by
          rw [hchoose]
          ac_rfl
    · simp [ht, Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge ht)]
  -- Alphabeta Math's Vandermonde proof counts blocks in steps 1.1–3.1.
  -- Use the registered sum directly. Step 4.1 justifies dropping the terms
  -- with t > r or t > ℓ. On t ≤ ℓ, choose_symm matches its second index.
  let term (t : Nat) := (r.choose t : Complex) * (ℓ.choose t : Complex)
  have reindex :
      ∑ t ∈ Finset.range (r + 1), term t = ∑ t ∈ Finset.range (ℓ + 1), term t := by
    let common := Finset.range (r + 1) ∩ Finset.range (ℓ + 1)
    have hr : ∑ t ∈ common, term t = ∑ t ∈ Finset.range (r + 1), term t := by
      refine Finset.sum_subset Finset.inter_subset_left (fun t ht hcommon => ?_)
      have hℓ : ℓ < t := by
        apply Nat.lt_of_not_ge
        intro htℓ
        exact hcommon (Finset.mem_inter.mpr ⟨ht, Finset.mem_range.mpr (Nat.lt_succ_of_le htℓ)⟩)
      simp [term, Nat.choose_eq_zero_of_lt hℓ]
    have hℓ : ∑ t ∈ common, term t = ∑ t ∈ Finset.range (ℓ + 1), term t := by
      refine Finset.sum_subset Finset.inter_subset_right (fun t ht hcommon => ?_)
      have hr : r < t := by
        apply Nat.lt_of_not_ge
        intro htr
        exact hcommon (Finset.mem_inter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le htr), ht⟩)
      simp [term, Nat.choose_eq_zero_of_lt hr]
    exact hr.symm.trans hℓ
  have convolution :
      ((r + ℓ).choose ℓ : Complex) = ∑ t ∈ Finset.range (ℓ + 1), term t := by
    have hv := congrArg (fun a : Nat => (a : Complex)) (VandermondeIdentity r ℓ ℓ)
    simp only [Nat.cast_sum, Nat.cast_mul] at hv
    refine hv.trans (Finset.sum_congr rfl (fun t ht => ?_))
    have ht' : t ≤ ℓ := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
    simp only [term, Nat.choose_symm ht']
  rw [leftCoeff, convolution, ← reindex, Finset.mul_sum]
  exact Finset.sum_congr rfl fun t _ => (rightCoeff t).symm

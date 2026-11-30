private theorem rec_eq_qbinom :
    (Nat.rec (motive := fun _ => Nat → Polynomial ℤ)
      (fun | 0 => 1 | _ + 1 => 0)
      (fun _ previous => fun
        | 0 => 1
        | k + 1 => previous k + (X : Polynomial ℤ) ^ (k + 1) * previous (k + 1))) =
      qbinom := by
  funext u v
  induction u generalizing v with
  | zero => cases v <;> simp [qbinom]
  | succ u ih =>
    cases v with
    | zero => simp [qbinom]
    | succ v => simp [qbinom, ← ih]

private abbrev QPoly := Polynomial ℚ
private abbrev QFrac := FractionRing QPoly

private noncomputable def q : QFrac := algebraMap QPoly QFrac X

private noncomputable def liftZ : Polynomial ℤ →+* QFrac :=
  (algebraMap QPoly QFrac).comp (Polynomial.mapRingHom (Int.castRingHom ℚ))

private theorem liftZ_pochhammer (n : ℕ) :
    liftZ (qqPochhammer n) = ∏ j ∈ Finset.range n, (1 - q ^ (j + 1)) := by
  simp [qqPochhammer, liftZ, q]

private theorem one_sub_q_pow_ne_zero {i : ℕ} (hi : 0 < i) : 1 - q ^ i ≠ 0 := by
  apply sub_ne_zero.mpr
  intro h
  have he : (1 : QPoly) = X ^ i := IsFractionRing.injective QPoly QFrac (by
    simpa only [map_one, map_pow, q] using h)
  have hc := congrArg (fun p : QPoly => AddMonoidAlgebra.coeff p i) he
  simp [coeff_one, hi.ne'] at hc

private theorem prod_succ_index {M : Type*} [CommMonoid M] (f : ℕ → M) (v : ℕ) :
    (∏ i ∈ Finset.range v, f (i + 1)) = ∏ i ∈ Finset.Icc 1 v, f i := by
  simpa only [Nat.Ico_zero_eq_range, Nat.zero_add, Finset.Ico_add_one_right_eq_Icc] using
    Finset.prod_Ico_add' f 0 v 1

/-
Section 1 gives the quotient product without a numbered proof of it. The
coordinator's checked Axiom Math identity first clears the denominators in
ℤ[X]. The adapter uses its precise hypothesis v ≤ u, maps to ℚ(q), then
cancels the common prefix and reindexes both products to [1,v].
-/
private theorem product_formula (u v : ℕ) (hv : v ≤ u) :
    liftZ (qbinom u v) =
      ∏ i ∈ Finset.Icc 1 v, (1 - q ^ (u - v + i)) / (1 - q ^ i) := by
  let a := u - v
  have hsum : a + v = u := Nat.sub_add_cancel hv
  have h := congrArg liftZ (qbinom_mul_qqPochhammer u v hv)
  simp only [map_mul, liftZ_pochhammer] at h
  change liftZ (qbinom u v) *
      ((∏ i ∈ Finset.range v, (1 - q ^ (i + 1))) *
        ∏ i ∈ Finset.range a, (1 - q ^ (i + 1))) =
      ∏ i ∈ Finset.range u, (1 - q ^ (i + 1)) at h
  have hsuffix :
      (∏ i ∈ Finset.range u, (1 - q ^ (i + 1))) =
        (∏ i ∈ Finset.range a, (1 - q ^ (i + 1))) *
          ∏ i ∈ Finset.Icc 1 v, (1 - q ^ (a + i)) := by
    rw [← hsum, Finset.prod_range_add, ← prod_succ_index (fun i => 1 - q ^ (a + i)) v]
    simp only [Nat.add_assoc]
  rw [hsuffix, prod_succ_index (fun i => 1 - q ^ i) v] at h
  have hprefix : (∏ i ∈ Finset.range a, (1 - q ^ (i + 1))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => one_sub_q_pow_ne_zero (Nat.succ_pos i)
  have hden : (∏ i ∈ Finset.Icc 1 v, (1 - q ^ i)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i hi => one_sub_q_pow_ne_zero (Finset.mem_Icc.mp hi).1
  rw [Finset.prod_div_distrib, eq_div_iff hden]
  refine mul_right_cancel₀ hprefix ?_
  rw [mul_comm (∏ i ∈ Finset.Icc 1 v, (1 - q ^ (u - v + i))) _]
  simpa only [mul_assoc] using h

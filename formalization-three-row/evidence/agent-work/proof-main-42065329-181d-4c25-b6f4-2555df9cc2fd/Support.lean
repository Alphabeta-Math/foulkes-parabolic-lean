namespace GaussianRationalProof

private theorem shifted_product {K : Type*} [CommMonoid K]
    (f : Nat → K) (w v : Nat) :
    (∏ i ∈ Finset.Icc 1 w, f i) * (∏ i ∈ Finset.Icc 1 v, f (w + i)) =
      ∏ i ∈ Finset.Icc 1 (w + v), f i := by
  induction v with
  | zero => simp
  | succ v ih =>
    rw [Finset.prod_Icc_succ_top (by omega) (fun i => f (w + i)),
      Nat.add_succ, Finset.prod_Icc_succ_top (by omega) f, ← mul_assoc, ih]

private theorem subtract_qintegers {K : Type*} [Field K] (q x : K)
    (hq : q ≠ 0) (h₁ : 1 - q ≠ 0) :
    (1 - x) / (1 - q) - (1 + q⁻¹) * ((1 - q * x) / (1 - q)) =
      -q⁻¹ * ((1 - q ^ 2 * x) / (1 - q)) := by
  field_simp [hq, h₁]
  ring

private theorem calculate {K : Type*} [Field K] (q x y B : K)
    (hq : q ≠ 0) (h₁ : 1 - q ≠ 0) (h₂ : 1 - q ^ 2 ≠ 0)
    (hy₁ : 1 - q * y ≠ 0) (hy₂ : 1 - q ^ 2 * y ≠ 0) :
    q⁻¹ *
        (B * ((1 - q ^ 2 * x * y) / (1 - q * y)) *
            ((1 - q ^ 3 * x * y) / (1 - q ^ 2 * y)) -
         (1 - q ^ 2 * x) / (1 - q) * (B * ((1 - q ^ 2 * x * y) / (1 - q * y)))) +
        ((1 - q * x) * (1 - q ^ 2 * x) / ((1 - q) * (1 - q ^ 2))) * B =
      q ^ 2 * ((1 - y) * (1 - q * y) / ((1 - q) * (1 - q ^ 2))) *
        (B * ((1 - x) * (1 - q * x) / ((1 - q * y) * (1 - q ^ 2 * y)))) := by
  -- Lemma 4, step 3. The article's x and y are q*x and q^2*y here.
  have bracket :
      (1 - q ^ 3 * x * y) / (1 - q ^ 2 * y) - (1 - q ^ 2 * x) / (1 - q) =
        -((1 - q * x) * (q * (1 - q * y))) / ((1 - q ^ 2 * y) * (1 - q)) := by
    field_simp [hy₂, h₁]
    ring
  -- Lemma 4, step 4. Collect the two terms over the common denominator.
  have numerator :
      -(1 - q ^ 2 * x * y) * (1 - q ^ 2) + (1 - q ^ 2 * x) * (1 - q ^ 2 * y) =
        q ^ 2 * (1 - x) * (1 - y) := by
    ring
  calc
    _ = q⁻¹ * (B * ((1 - q ^ 2 * x * y) / (1 - q * y))) *
          ((1 - q ^ 3 * x * y) / (1 - q ^ 2 * y) - (1 - q ^ 2 * x) / (1 - q)) +
        ((1 - q * x) * (1 - q ^ 2 * x) / ((1 - q) * (1 - q ^ 2))) * B := by ring
    _ = B * ((1 - q * x) / ((1 - q) * (1 - q ^ 2) * (1 - q ^ 2 * y))) *
        (-(1 - q ^ 2 * x * y) * (1 - q ^ 2) + (1 - q ^ 2 * x) * (1 - q ^ 2 * y)) := by
      rw [bracket]
      field_simp [hq, h₁, h₂, hy₁, hy₂]
    -- Lemma 4, step 5. Match the remaining factors to the two Gaussians.
    _ = _ := by
      rw [numerator]
      field_simp [h₁, h₂, hy₁, hy₂]

end GaussianRationalProof

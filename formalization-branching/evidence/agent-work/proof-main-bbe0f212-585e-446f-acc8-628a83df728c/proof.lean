open scoped BigOperators in
open BranchingMomentDerivativeDetail in
by
  classical
  intro n γ hγ hγnonneg V _ _ _ ρ hirr hpoly htop form hHerm hpos hunitary
    dE hadj F E H gW W weylWord c hc p s S k b a hk μ w hw hμ hhighest
    K P T rise normSq G
  -- Xiao (4) supplies the actual moments of w with the same interlacing,
  -- unit normalization, weight, and Levi-highest hypotheses. The polynomial
  -- in (5) is already truncated at P in the statement. The supplier's
  -- terminal vanishing justifies that cutoff in the article's infinite notation.
  -- Lemma 2 identifies the derivative with the overlap. Here (5) only
  -- evaluates the derivative, so the norm formula suffices.
  have hm := RootStringNormMoments n γ hγ hγnonneg V ρ hirr hpoly htop
    form hHerm hpos hunitary hadj c hc hk w hw hμ hhighest
  have hs (j : Fin n) : 0 ≤ s j := sub_nonneg.mpr (hc j).2
  have hS : 0 ≤ S := Finset.sum_nonneg fun j _ => hs j
  have hP : P = K + T := by
    change p.toNat = k.toNat + S.toNat
    have h : k + S = p := sub_add_cancel p S
    rw [← Int.toNat_add hk hS, h]
  have hb (j : Fin n) : 0 ≤ b j := by
    have h := (hm.2.2.2.2.1 j).2.1
    change (Int.ofNat j.val + 2) ≤ b j at h
    exact le_trans (add_nonneg (Int.natCast_nonneg _) (by decide)) h
  have ha (j : Fin n) : 0 ≤ a j := add_nonneg (hb j) (hs j)
  let coeff : Nat → Complex := fun i =>
    Complex.ofReal (normSq ((F ^ i) w)) / (i.factorial : Complex) ^ 2
  have hcoeff (i : Nat) (hi : i ≤ P) :
      coeff i = (P.choose i : Complex) * ∏ j, rising (a j).toNat i / rising (b j).toNat i := by
    have hip : Int.ofNat i ≤ p := by
      have hp : 0 ≤ p := by
        change 0 ≤ γ 0 - γ 1
        exact sub_nonneg.mpr (hγ (Fin.zero_le _))
      have hcast : (P : Int) = p := Int.toNat_of_nonneg hp
      exact hcast ▸ (Int.ofNat_le.mpr hi)
    exact moment_coefficient a b ha hb P i _ (hm.1 i hip).1
  change Polynomial.eval (-1) (Nat.iterate Polynomial.derivative K
    (∑ i ∈ Finset.range (P + 1), Polynomial.C (coeff i) * Polynomial.X ^ i)) = _
  rw [derivative_sum P K T hP]
  -- In (5), the derivative multiplier and the original binomial coefficient
  -- are combined using Nat.choose_mul. This is the factorial cancellation
  -- written as a product identity. The quotient split uses div_mul_div_comm,
  -- valid even for totalized division. Interlacing also gives positive bases.
  change _ = (P.descFactorial K : Complex) *
    (∏ j, rising (a j).toNat K / rising (b j).toNat K) *
      ∑ l ∈ Finset.range (T + 1), (-1 : Complex) ^ l * (T.choose l : Complex) *
        ∏ j, rising (a j + k).toNat l / rising (b j + k).toNat l
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l hl
  have hlT : l ≤ T := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
  have hKl : K + l ≤ P := hP ▸ Nat.add_le_add_left hlT K
  rw [hcoeff _ hKl, split_rising_prod]
  have haK (j : Fin n) : (a j + k).toNat = (a j).toNat + K :=
    Int.toNat_add (ha j) hk
  have hbK (j : Fin n) : (b j + k).toNat = (b j).toNat + K :=
    Int.toNat_add (hb j) hk
  simp_rw [haK, hbK]
  rw [mul_right_comm (P.choose (K + l) : Complex), choose_derivative P K T l hP]
  ac_rfl

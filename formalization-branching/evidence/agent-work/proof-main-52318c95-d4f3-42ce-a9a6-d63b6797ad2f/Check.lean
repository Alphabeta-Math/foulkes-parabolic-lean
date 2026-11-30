import Mathlib.Basic.Complex.Basic
import Mathlib.Algebra.Polynomial.BigOperators
import FoulkesBranching.RisingFactorial

set_option maxHeartbeats 2000000

theorem RisingFactorialRatioPolynomial : (∀ (n : Nat) (γ : Fin (n + 2) → Int) (c : Fin n → Int),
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
  Polynomial.leadingCoeff Q = 1 / Finset.prod Finset.univ D) :=
(by
  intro n γ c hγ _hγNonneg hinterlace index p s S k b a hk base D ratio Q
  -- The interlacing on p. 1 gives s_j ≥ 0 and b_j ≥ j for equation (5).
  -- Keep the article's integer parameters and check the natural casts before
  -- applying the factorial identities.
  have hs (j : Fin n) : 0 ≤ s j := sub_nonneg.mpr (hinterlace j).2
  have hindex (j : Fin n) : 2 ≤ index j := by
    change 2 ≤ (↑(j.val + 1 + 1) : Int)
    omega
  have hb (j : Fin n) : index j ≤ b j := by
    have hle : (1 : Fin (n + 2)) ≤ (j.succ.castSucc) := by
      change 1 ≤ j.val + 1
      omega
    have hc := le_trans (hinterlace j).1 (hγ hle)
    exact le_add_of_nonneg_left (sub_nonneg.mpr hc)
  have ha (j : Fin n) : a j = γ 1 - γ j.succ.succ + index j := by
    change γ 1 - c j + index j + (c j - γ j.succ.succ) = _
    omega
  have hbaseInt (j : Fin n) : 0 < b j + k := by
    have hj := hindex j
    have hjb := hb j
    omega
  have hbase (j : Fin n) : 0 < base j := by
    change 0 < (b j + k).toNat
    have hu := hbaseInt j
    omega
  have hshift (j : Fin n) : (a j + k).toNat = base j + (s j).toNat := by
    change (b j + s j + k).toNat = (b j + k).toNat + (s j).toNat
    have hu := hbaseInt j
    have hsj := hs j
    omega
  have hfactorial (u t : Nat) (hu : 0 < u) : (u.ascFactorial t : Complex) ≠ 0 := by
    obtain ⟨v, rfl⟩ : ∃ v : Nat, u = v + 1 := ⟨u - 1, by omega⟩
    exact Nat.cast_ne_zero.mpr (Nat.ascFactorial_pos v t).ne'
  -- The ratio step immediately after (5) comes from splitting one product
  -- at the two possible lengths. Both denominators are nonzero.
  have hratio (j : Fin n) (ℓ : Nat) :
      ratio j ℓ = ((base j + ℓ).ascFactorial (s j).toNat : Complex) / D j := by
    let u := base j
    let t := (s j).toNat
    change (((a j + k).toNat).ascFactorial ℓ : Complex) / (u.ascFactorial ℓ : Complex) =
      ((u + ℓ).ascFactorial t : Complex) / (u.ascFactorial t : Complex)
    rw [hshift j]
    change ((u + t).ascFactorial ℓ : Complex) / (u.ascFactorial ℓ : Complex) =
      ((u + ℓ).ascFactorial t : Complex) / (u.ascFactorial t : Complex)
    apply (div_eq_div_iff (hfactorial u ℓ (hbase j)) (hfactorial u t (hbase j))).2
    calc
      ((u + t).ascFactorial ℓ : Complex) * (u.ascFactorial t : Complex) =
          (u.ascFactorial (t + ℓ) : Complex) := by
        rw [mul_comm, ← Nat.cast_mul, Nat.ascFactorial_mul_ascFactorial]
      _ = ((u + ℓ).ascFactorial t : Complex) * (u.ascFactorial ℓ : Complex) := by
        rw [mul_comm _ (u.ascFactorial ℓ : Complex), ← Nat.cast_mul,
          Nat.ascFactorial_mul_ascFactorial, Nat.add_comm ℓ t]
  let P (j : Fin n) : Polynomial Complex :=
    (RisingFactorial Complex (s j).toNat).comp
      (Polynomial.X + Polynomial.C (base j : Complex))
  let product : Polynomial Complex := Finset.prod Finset.univ P
  let scalar : Complex := 1 / Finset.prod Finset.univ D
  -- For the polynomial step following (5), the explicit factors are
  -- translated Pochhammer polynomials, evaluated at natural arguments.
  have heval (j : Fin n) (ℓ : Nat) :
      (P j).eval (ℓ : Complex) = ((base j + ℓ).ascFactorial (s j).toNat : Complex) := by
    change ((ascPochhammer Complex (s j).toNat).comp
      (Polynomial.X + Polynomial.C (base j : Complex))).eval (ℓ : Complex) = _
    rw [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
      add_comm (ℓ : Complex), ← Nat.cast_add, ascPochhammer_nat_eq_natCast_ascFactorial]
  have hmonic (j : Fin n) : (P j).Monic :=
    (monic_ascPochhammer Complex (s j).toNat).comp_X_add_C (base j : Complex)
  have hproduct : product.Monic :=
    Polynomial.monic_prod_of_monic _ _ (fun j _ => hmonic j)
  refine ⟨fun j => ⟨hindex j, hb j, ha j⟩, hratio, ?_, ?_, ?_⟩
  · intro ℓ
    change (Polynomial.C scalar * product).eval (ℓ : Complex) = _
    rw [Polynomial.eval_mul, Polynomial.eval_C]
    change (1 / Finset.prod Finset.univ D) *
      (Finset.prod Finset.univ P).eval (ℓ : Complex) = _
    rw [Polynomial.eval_prod, one_div, mul_comm, ← div_eq_mul_inv, ← Finset.prod_div_distrib]
    exact Finset.prod_congr rfl (fun j _ => by rw [heval, hratio])
  · -- The degree claim after (5) needs the product and its scalar to be
    -- nonzero. Monicity also covers the empty product at rank two.
    have hnatDegree (j : Fin n) : (P j).natDegree = (s j).toNat := by
      change ((ascPochhammer Complex (s j).toNat).comp
        (Polynomial.X + Polynomial.C (base j : Complex))).natDegree = _
      rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_add_C, mul_one,
        ascPochhammer_natDegree]
    have hsum : Finset.sum Finset.univ (fun j => (s j).toNat) = S.toNat := by
      have hcast : (↑(Finset.sum Finset.univ (fun j => (s j).toNat)) : Int) = S := by
        rw [Nat.cast_sum]
        exact Finset.sum_congr rfl (fun j _ => Int.toNat_of_nonneg (hs j))
      omega
    have hproductDegree : product.natDegree = S.toNat := by
      change (Finset.prod Finset.univ P).natDegree = _
      rw [Polynomial.natDegree_prod_of_monic _ _ (fun j _ => hmonic j), ← hsum]
      exact Finset.sum_congr rfl (fun j _ => hnatDegree j)
    have hD : Finset.prod Finset.univ D ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun j _ => hfactorial (base j) (s j).toNat (hbase j))
    have hscalar : scalar ≠ 0 := div_ne_zero one_ne_zero hD
    change (Polynomial.C scalar * product).degree = _
    rw [Polynomial.degree_C_mul hscalar, Polynomial.degree_eq_natDegree hproduct.ne_zero,
      hproductDegree]
  · -- After (5), the reciprocal denominator supplies the leading coefficient
    -- because the unscaled product is monic.
    change (Polynomial.C scalar * product).leadingCoeff = scalar
    rw [Polynomial.leadingCoeff_mul_monic hproduct, Polynomial.leadingCoeff_C])

#print axioms RisingFactorialRatioPolynomial

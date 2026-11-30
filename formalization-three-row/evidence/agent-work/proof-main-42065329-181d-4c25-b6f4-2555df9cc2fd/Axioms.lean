import TauCeti.RepresentationTheory.Symmetric.FrobeniusCharacteristic
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Bialternant
import TauCeti.RepresentationTheory.Induction.Permutation
import TauCeti.RepresentationTheory.Induction.FiniteDimensional.Adjunction
import TauCeti.GroupTheory.Perm.WreathProduct.Basic
import FoulkesThreeRow.LowThirdWeightFormulas
import FoulkesThreeRow.GaussianRectangleEnumeration

set_option maxHeartbeats 2000000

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

theorem GaussianRationalIdentities : (
∀ (a b : Nat), 4 ≤ a → 4 ≤ b →
  let qInteger : Nat → Polynomial Rat :=
    fun s => Finset.sum (Finset.range s) (fun j => (Polynomial.X : Polynomial Rat) ^ j)
  let gaussianInt : Nat → Nat → Polynomial Int :=
    Nat.rec (motive := fun _ => Nat → Polynomial Int)
      (fun
        | 0 => 1
        | _ + 1 => 0)
      (fun _ previous => fun
        | 0 => 1
        | k + 1 => previous k + (Polynomial.X : Polynomial Int) ^ (k + 1) * previous (k + 1))
  let gaussian : Nat → Nat → Polynomial Rat :=
    fun u v => Polynomial.map (Int.castRingHom Rat) (gaussianInt u v)
  let P : Nat → Nat → Polynomial Rat := fun n c => gaussian (c + n) n
  let embed := algebraMap (Polynomial Rat) (FractionRing (Polynomial Rat))
  let q := embed Polynomial.X
  embed (qInteger (a - 1) * P (b - 1) a + gaussian (a + 1) 2 * P (b - 2) a)
      - (1 + q⁻¹) * embed (qInteger a * P (b - 1) a)
      + q⁻¹ * embed (P b a)
    = embed ((Polynomial.X : Polynomial Rat) ^ 2 * gaussian (b - 1) 2 *
        gaussian (a + b - 2) b)
) :=
(by
  classical
  -- The step numbers follow the calculations in Ian Xiao's proof of Lemma 4.
  -- The endpoint already substitutes the corrected formulas of Lemma 2
  -- (LowThirdWeightFormulas). The 18 March 2020 NSF preprint of
  -- Dörfler–Ikenmeyer–Panova uses [a]_q for a repeated weight in Proposition
  -- 4.5 (PDF p. 10). Repeating exponent j contributes q^(2*j), giving [a]_(q²).
  -- The error propagates to its Proposition 4.8 (PDF p. 12). At a=b=4 and
  -- λ=(11,3,2), the six terms 14−10−9+5+4−3 give 1, versus the printed 3.
  -- Xiao's Lemma 2 uses the corrected term. See https://par.nsf.gov/servlets/purl/10173796
  intro a b ha hb qInteger gaussianInt gaussian P embed q
  let K := FractionRing (Polynomial Rat)
  let f (n : Nat) : K := 1 - q ^ n
  let W (n : Nat) : K := ∏ i ∈ Finset.Icc 1 n, f i
  let G (u v : Nat) : K := embed (gaussian u v)
  let R (n : Nat) : K := G (a + n) n
  let S (n : Nat) : K := embed (qInteger n)
  have hinj : Function.Injective embed := IsFractionRing.injective (Polynomial Rat) K
  have hq : q ≠ 0 := fun h => Polynomial.X_ne_zero (hinj (by simpa only [map_zero] using h))
  -- A positive power of X has coefficient 1 at its degree, while 1 has 0.
  have hf (n : Nat) (hn : 0 < n) : f n ≠ 0 := by
    intro h
    have hp : (1 : Polynomial Rat) = Polynomial.X ^ n := by
      apply hinj
      simpa only [map_one, map_pow] using sub_eq_zero.mp h
    have hc := congrArg (fun p : Polynomial Rat => p.coeff n) hp
    simp [Polynomial.coeff_one, Nat.ne_of_gt hn] at hc
  have hW (n : Nat) : W n ≠ 0 := by
    exact Finset.prod_ne_zero_iff.mpr fun i hi => hf i (Finset.mem_Icc.mp hi).1
  have hWs (n : Nat) : W (n + 1) = W n * f (n + 1) :=
    Finset.prod_Icc_succ_top (by omega) f
  have hproduct (u v : Nat) (h : v ≤ u) :
      G u v = ∏ i ∈ Finset.Icc 1 v, f (u - v + i) / f i :=
    GaussianRectangleEnumeration.1 u v h
  -- Lemma 4, step 2. GaussianRectangleEnumeration.1 gives the indexed
  -- product for v ≤ u, with the same Nat.rec polynomial and embedding.
  -- Its registered proof adapts AxiomMath/QBinomialTrace at 78101ae.
  -- https://github.com/AxiomMath/QBinomialTrace/blob/78101ae7e977d8c415c05bf7c3aafd548120ca8f/QBinomialTrace/solution.lean#L191
  -- First split the full product into its prefix and the shifted interval.
  -- Cross-multiplication then yields all three comparisons with P(b-2,a).
  have hG (w v : Nat) : G (w + v) v = W (w + v) / (W v * W w) := by
    rw [hproduct _ _ (by omega), Nat.add_sub_cancel_right, Finset.prod_div_distrib]
    apply (eq_div_iff (mul_ne_zero (hW _) (hW _))).2
    change (_ / W v) * (W v * W w) = W (w + v)
    rw [← mul_assoc, div_mul_cancel₀ _ (hW _)]
    simpa only [mul_comm] using GaussianRationalProof.shifted_product f w v
  have hR (n : Nat) : R (n + 1) = R n * (f (a + n + 1) / f (n + 1)) := by
    change G (a + (n + 1)) (n + 1) = G (a + n) n * _
    rw [hG, hG, ← Nat.add_assoc, hWs (a + n), hWs n]
    field_simp [hW, hf _ (Nat.succ_pos n)]
  have hTwo (w : Nat) : G (w + 2) 2 = f (w + 1) * f (w + 2) / (f 1 * f 2) := by
    rw [hG w 2, hWs (w + 1), hWs w, hWs 1]
    have hW1 : W 1 = f 1 := by simp [W]
    rw [hW1]
    field_simp [hW, hf 1 (by decide), hf 2 (by decide)]
  have hFixed (w v : Nat) :
      G (w + (v + 2)) (v + 2) =
        G ((w + 2) + v) v * (f (w + 1) * f (w + 2) / (f (v + 1) * f (v + 2))) := by
    rw [hG, hG, show w + (v + 2) = w + 2 + v by omega]
    rw [show v + 2 = (v + 1) + 1 by omega, show w + 2 = (w + 1) + 1 by omega,
      hWs (v + 1), hWs v, hWs (w + 1), hWs w]
    have hv₁ := hf (v + 1) (by omega)
    have hv₂ := hf (v + 2) (by omega)
    have hw₁ := hf (w + 1) (by omega)
    have hw₂ := hf (w + 2) (by omega)
    field_simp [hW, hv₁, hv₂, hw₁, hw₂]
  -- Lemma 4, step 1. Use the geometric sum to get the q-integer quotient.
  have hS (n : Nat) : S n = f n / f 1 := by
    apply (eq_div_iff (hf 1 (by decide))).2
    change embed (∑ i ∈ Finset.range n, (Polynomial.X : Polynomial Rat) ^ i) * (1 - q ^ 1) =
      1 - q ^ n
    simpa only [map_sum, map_pow, pow_one] using geom_sum_mul_neg q n

  -- Write x=q^(a-1) and y=q^(b-2) so the article's x/q and y/q² are
  -- natural powers. Retain B as a common factor throughout the calculation.
  let x := q ^ (a - 1)
  let y := q ^ (b - 2)
  let B := R (b - 2)
  have hxa : q ^ a = q * x := by
    conv_lhs => rw [show a = 1 + (a - 1) by omega, pow_add, pow_one]
  have hxa₁ : q ^ (a + 1) = q ^ 2 * x := by
    conv_lhs => rw [show a + 1 = 2 + (a - 1) by omega, pow_add]
  have hyb₁ : q ^ (b - 1) = q * y := by
    conv_lhs => rw [show b - 1 = 1 + (b - 2) by omega, pow_add, pow_one]
  have hyb : q ^ b = q ^ 2 * y := by
    conv_lhs => rw [show b = 2 + (b - 2) by omega, pow_add]
  have hxy₁ : q ^ (a + b - 1) = q ^ 2 * x * y := by
    conv_lhs => rw [show a + b - 1 = (2 + (a - 1)) + (b - 2) by omega, pow_add, pow_add]
  have hxy : q ^ (a + b) = q ^ 3 * x * y := by
    conv_lhs => rw [show a + b = (3 + (a - 1)) + (b - 2) by omega, pow_add, pow_add]
  have h₁ : 1 - q ≠ 0 := by simpa only [f, pow_one] using hf 1 (by decide)
  have h₂ : 1 - q ^ 2 ≠ 0 := hf 2 (by decide)
  have hy₁ : 1 - q * y ≠ 0 := by
    simpa only [f, hyb₁] using hf (b - 1) (by omega)
  have hy₂ : 1 - q ^ 2 * y ≠ 0 := by
    simpa only [f, hyb] using hf b (by omega)
  have hRb₁ : R (b - 1) = B * ((1 - q ^ 2 * x * y) / (1 - q * y)) := by
    have h := hR (b - 2)
    rw [show b - 2 + 1 = b - 1 by omega, show a + (b - 2) + 1 = a + b - 1 by omega] at h
    simpa only [f, hxy₁, hyb₁] using h
  have hRb : R b = R (b - 1) * ((1 - q ^ 3 * x * y) / (1 - q ^ 2 * y)) := by
    have h := hR (b - 1)
    rw [show b - 1 + 1 = b by omega, show a + (b - 1) + 1 = a + b by omega] at h
    simpa only [f, hxy, hyb] using h
  have hGa : G (a + 1) 2 = (1 - q * x) * (1 - q ^ 2 * x) / ((1 - q) * (1 - q ^ 2)) := by
    have h := hTwo (a - 1)
    rw [show a - 1 + 2 = a + 1 by omega, show a - 1 + 1 = a by omega] at h
    simpa only [f, pow_one, hxa, hxa₁] using h
  have hGb : G (b - 1) 2 = (1 - y) * (1 - q * y) / ((1 - q) * (1 - q ^ 2)) := by
    have h := hTwo (b - 3)
    rw [show b - 3 + 2 = b - 1 by omega, show b - 3 + 1 = b - 2 by omega] at h
    simpa only [f, pow_one, hyb₁] using h
  have hGab : G (a + b - 2) b =
      B * ((1 - x) * (1 - q * x) / ((1 - q * y) * (1 - q ^ 2 * y))) := by
    have h := hFixed (a - 2) (b - 2)
    rw [show b - 2 + 2 = b by omega, show a - 2 + b = a + b - 2 by omega,
      show a - 2 + 2 = a by omega, show a - 2 + 1 = a - 1 by omega,
      show b - 2 + 1 = b - 1 by omega] at h
    simpa only [f, hxa, hyb₁, hyb] using h
  have hSub : S (a - 1) - (1 + q⁻¹) * S a = -q⁻¹ * S (a + 1) := by
    simpa only [hS, f, pow_one, hxa, hxa₁] using
      GaussianRationalProof.subtract_qintegers q x hq h₁
  simp only [map_add, map_mul, map_pow]
  change S (a - 1) * R (b - 1) + G (a + 1) 2 * B -
      (1 + q⁻¹) * (S a * R (b - 1)) + q⁻¹ * R b =
        q ^ 2 * G (b - 1) 2 * G (a + b - 2) b
  calc
    _ = (S (a - 1) - (1 + q⁻¹) * S a) * R (b - 1) +
        G (a + 1) 2 * B + q⁻¹ * R b := by ring
    _ = q⁻¹ * (R b - S (a + 1) * R (b - 1)) + G (a + 1) 2 * B := by
      rw [hSub]
      ring
    _ = _ := by
      rw [hRb, hRb₁, hS, hGa, hGb, hGab]
      simpa only [f, pow_one, hxa₁] using
        GaussianRationalProof.calculate q x y B hq h₁ h₂ hy₁ hy₂)

#print axioms GaussianRationalIdentities
#print axioms GaussianRectangleEnumeration
#print axioms LowThirdWeightFormulas

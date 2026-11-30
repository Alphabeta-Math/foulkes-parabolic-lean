import TauCeti.RepresentationTheory.Symmetric.FrobeniusCharacteristic
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Bialternant
import TauCeti.RepresentationTheory.Induction.Permutation
import TauCeti.RepresentationTheory.Induction.FiniteDimensional.Adjunction
import TauCeti.GroupTheory.Perm.WreathProduct.Basic
import FoulkesThreeRow.RepeatedThirdWeightCorrection
import FoulkesThreeRow.GaussianRectangleEnumeration

set_option maxHeartbeats 2000000

namespace FoulkesSwapDifferenceProof

open scoped BigOperators

private abbrev QPoly := Polynomial Rat
private abbrev QFrac := FractionRing QPoly

private noncomputable def embed : QPoly →+* QFrac := algebraMap QPoly QFrac
private noncomputable def q : QFrac := embed Polynomial.X

private noncomputable def qInteger (x : QPoly) (s : Nat) : QPoly :=
  ∑ j ∈ Finset.range s, x ^ j

private noncomputable def gaussianInt : Nat → Nat → Polynomial Int :=
  Nat.rec (motive := fun _ => Nat → Polynomial Int)
    (fun | 0 => 1 | _ + 1 => 0)
    (fun _ previous => fun
      | 0 => 1
      | k + 1 => previous k + (Polynomial.X : Polynomial Int) ^ (k + 1) * previous (k + 1))

private noncomputable def gaussian (u v : Nat) : QPoly :=
  Polynomial.map (Int.castRingHom Rat) (gaussianInt u v)

private noncomputable def factor (i : Nat) : QFrac := 1 - q ^ i
private noncomputable def poch (n : Nat) : QFrac := ∏ i ∈ Finset.Icc 1 n, factor i

private theorem factor_ne_zero {i : Nat} (hi : 0 < i) : factor i ≠ 0 := by
  intro h
  have hpow : (1 : QPoly) = Polynomial.X ^ i :=
    IsFractionRing.injective QPoly QFrac (by
      simpa only [factor, sub_eq_zero, q, map_one, map_pow, embed] using h)
  have hcoeff := congrArg (fun p : QPoly => p.coeff i) hpow
  simp [Polynomial.coeff_one, hi.ne'] at hcoeff

private theorem poch_ne_zero (n : Nat) : poch n ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _i hi => factor_ne_zero (Finset.mem_Icc.mp hi).1

private theorem prod_succ_index {M : Type*} [CommMonoid M] (f : Nat → M) (n : Nat) :
    (∏ i ∈ Finset.range n, f (i + 1)) = ∏ i ∈ Finset.Icc 1 n, f i := by
  simpa only [Nat.Ico_zero_eq_range, Nat.zero_add, Finset.Ico_add_one_right_eq_Icc] using
    Finset.prod_Ico_add' f 0 n 1

-- Alphabeta Math §1 supplies the Gaussian product. As in the rational
-- calculation of Lemma 4, clear its denominator in ℚ(q). Here the
-- rectangle has sides c and n, with its lower index n ≤ c+n.
private theorem gaussian_cleared (c n : Nat) :
    embed (gaussian (c + n) n) * (poch c * poch n) = poch (c + n) := by
  have h : embed (gaussian (c + n) n) =
      ∏ i ∈ Finset.Icc 1 n, (1 - q ^ (c + n - n + i)) / (1 - q ^ i) :=
    GaussianRectangleEnumeration.1 (c + n) n (Nat.le_add_left n c)
  rw [Nat.add_sub_cancel_right, Finset.prod_div_distrib] at h
  have hclear : embed (gaussian (c + n) n) * poch n =
      ∏ i ∈ Finset.Icc 1 n, factor (c + i) := (eq_div_iff (poch_ne_zero n)).mp h
  have hsplit : poch (c + n) = poch c * ∏ i ∈ Finset.Icc 1 n, factor (c + i) := by
    rw [poch, poch, ← prod_succ_index, ← prod_succ_index, ← prod_succ_index]
    simpa only [Nat.add_assoc] using Finset.prod_range_add (fun i => factor (i + 1)) c n
  rw [hsplit, ← hclear]
  ring

private theorem poch_last_two (c : Nat) (hc : 2 ≤ c) :
    poch c = poch (c - 2) * factor c * factor (c - 1) := by
  have hc₁ : c - 1 + 1 = c := by omega
  have hc₂ : c - 2 + 1 = c - 1 := by omega
  have split (k : Nat) : poch (k + 1) = poch k * factor (k + 1) :=
    Finset.prod_Icc_succ_top (by omega) factor
  have h₁ := split (c - 1)
  have h₂ := split (c - 2)
  rw [hc₁] at h₁
  rw [hc₂] at h₂
  rw [h₁, h₂, mul_right_comm]

private noncomputable def prefactor : QFrac := q * (1 - q) / factor 2

-- Lemma 2 and §5 compare the diagonal weights X^j and X^(2*j).
-- Geometric sums factor their first difference. The pinned defect ledger's
-- factored display omits (1-q), which is retained by its unfactored display.
-- Its omission changes the degree-3 coefficient at a=b=4 from 2 to 3.
-- https://github.com/Alphabeta-Math/foulkes-parabolic-lean/blob/a8819d7d484444e4914a0736dc3ba8b952523fb8/docs/research/literature-error-ledger.json#L136
private theorem scalar_factor (c : Nat) (hc : 2 ≤ c) :
    embed ((1 - Polynomial.X) * (qInteger Polynomial.X c - qInteger (Polynomial.X ^ 2) c)) =
      prefactor * (factor c * factor (c - 1)) := by
  let S (x : QFrac) := ∑ j ∈ Finset.range c, x ^ j
  have hmap (x : QPoly) : embed (qInteger x c) = S (embed x) := by
    simp only [qInteger, S, map_sum, map_pow]
  have hq : embed Polynomial.X = q := rfl
  simp only [map_mul, map_sub, map_one, hmap, map_pow, hq]
  unfold prefactor
  rw [div_mul_eq_mul_div₀]
  apply (eq_div_iff (factor_ne_zero (i := 2) (by decide))).2
  change (1 - q) * (S q - S (q ^ 2)) * (1 - q ^ 2) =
    q * (1 - q) * ((1 - q ^ c) * (1 - q ^ (c - 1)))
  have hpow : (q ^ 2) ^ c = (q ^ c) ^ 2 := by
    rw [← pow_mul, ← pow_mul, Nat.mul_comm 2 c]
  have hlast : q ^ c = q ^ (c - 1) * q := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ c)]
  calc
    _ = (S q * (1 - q)) * (1 - q ^ 2) - (S (q ^ 2) * (1 - q ^ 2)) * (1 - q) := by ring
    _ = _ := by
      dsimp only [S]
      rw [geom_sum_mul_neg, geom_sum_mul_neg, hpow, hlast]
      ring

private noncomputable def error (c n : Nat) : QPoly :=
  (1 - Polynomial.X) *
    ((qInteger Polynomial.X c - qInteger (Polynomial.X ^ 2) c) * gaussian (c + (n - 2)) (n - 2))

private theorem normalized (c n : Nat) (hc : 2 ≤ c) :
    embed (error c n) =
      prefactor * poch (c + (n - 2)) / (poch (c - 2) * poch (n - 2)) := by
  rw [error, ← mul_assoc, map_mul, scalar_factor c hc]
  apply (eq_div_iff (mul_ne_zero (poch_ne_zero (c - 2)) (poch_ne_zero (n - 2)))).2
  calc
    _ = prefactor * (embed (gaussian (c + (n - 2)) (n - 2)) * (poch c * poch (n - 2))) := by
      rw [poch_last_two c hc]
      ring
    _ = _ := by rw [gaussian_cleared]

private theorem symmetric (a b : Nat) (ha : 4 ≤ a) (hb : 4 ≤ b) :
    error a b = error b a := by
  apply IsFractionRing.injective QPoly QFrac
  change embed (error a b) = embed (error b a)
  rw [normalized a b (by omega), normalized b a (by omega),
    show a + (b - 2) = b + (a - 2) by omega, mul_comm (poch (a - 2))]

end FoulkesSwapDifferenceProof

theorem SwapDifferenceCancellation : (
∀ (a b : Nat), 4 ≤ a → 4 ≤ b →
  let q : Polynomial Rat := Polynomial.X
  let qInteger (x : Polynomial Rat) (s : Nat) : Polynomial Rat :=
    Finset.sum (Finset.range s) (fun j => x ^ j)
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
  let P (n c : Nat) : Polynomial Rat := gaussian (c + n) n
  let error (c n : Nat) : Polynomial Rat :=
    (1 - q) * ((qInteger q c - qInteger (q ^ 2) c) * P (n - 2) c)
  let printedThirdWeightTwo (c n : Nat) : Polynomial Rat :=
    qInteger q c * P (n - 2) c + qInteger q (c - 1) * P (n - 1) c +
      q * gaussian c 2 * P (n - 2) c
  let printedIndividual (c n : Nat) : Polynomial Rat :=
    (q - q ^ 2) * printedThirdWeightTwo c n +
      (q ^ 2 - 1) * (qInteger q c * P (n - 1) c) + (1 - q) * P n c
  let printedMultiplicity (c n r : Nat) : Complex :=
    AddMonoidAlgebra.coeff (Polynomial.map (Rat.castHom Complex) (printedIndividual c n)) (r + 1)
  let multiplicity (c n r : Nat) (hbound : 2 * r + 2 ≤ c * n) : Nat :=
    let N := c * n
    let G := Equiv.Perm (Fin N)
    let reindex : Fin n × Fin c ≃ Fin N :=
      Equiv.trans finProdFinEquiv (finCongr (Nat.mul_comm n c))
    let H : Subgroup G :=
      MonoidHom.range (MonoidHom.comp (MulEquiv.toMonoidHom (Equiv.permCongrHom reindex))
        (TauCeti.WreathProduct.imprimitiveToPerm (Equiv.Perm (Fin c)) (Fin n) (Fin c)))
    let F : FDRep Complex G :=
      TauCeti.indFDRep (S := H) (FDRep.of (Representation.trivial Complex ↥H Complex))
    let first := N - r - 2
    let shape : Nat.Partition N :=
      Nat.Partition.ofSums N (↑[first, r, 2] : Multiset Nat) (by
        simp only [Multiset.sum_coe, List.sum_cons, List.sum_nil, add_zero]
        dsimp only [first, N]
        omega)
    Module.finrank Complex (Quiver.Hom (TauCeti.spechtModuleℂ shape) F)
  error a b = error b a ∧
    ∀ (r : Nat), 2 ≤ r → ∀ (hbound : 2 * r + 2 ≤ a * b),
      let hswap : 2 * r + 2 ≤ b * a := (Nat.mul_comm a b) ▸ hbound
      printedMultiplicity a b r - printedMultiplicity b a r =
        (multiplicity a b r hbound : Complex) - (multiplicity b a r hswap : Complex)
) :=
(by
  intro a b ha hb q qInteger gaussianInt gaussian P error printedThirdWeightTwo
    printedIndividual printedMultiplicity multiplicity
  have hs : error a b = error b a := FoulkesSwapDifferenceProof.symmetric a b ha hb
  refine ⟨hs, ?_⟩
  intro r hr hbound hswap
  -- Alphabeta Math §5, p. 4, uses Lemma 2 (repeated weight) and Lemma 3
  -- (Weyl coefficient). The registered correction gives printed minus actual
  -- at degree r+1 as the degree-r coefficient of this error. Use the same r
  -- in both orders, transporting its product bound along Nat.mul_comm.
  -- Dörfler–Ikenmeyer–Panova, 18 March 2020 NSF preprint,
  -- PDF pp. 10 and 12. https://par.nsf.gov/servlets/purl/10173796
  -- Proposition 4.5 uses [a]_q for the doubled monomials q^(2*j);
  -- the propagated Proposition 4.8 gives 3 at (a,b,λ)=(4,4,(11,3,2)),
  -- where the six Weyl terms 14-10-9+5+4-3 give 1.
  -- The cancellation below removes this error in the swap comparison of
  -- Proposition 4.9 and Corollary 4.10 for that inspected preprint.
  have hab : printedMultiplicity a b r - (multiplicity a b r hbound : Complex) =
      (Polynomial.map (Rat.castHom Complex) (error a b)).coeff r :=
    (RepeatedThirdWeightCorrection a b ha hb).2.2 r hr hbound
  have hba : printedMultiplicity b a r - (multiplicity b a r hswap : Complex) =
      (Polynomial.map (Rat.castHom Complex) (error b a)).coeff r :=
    (RepeatedThirdWeightCorrection b a hb ha).2.2 r hr hswap
  rw [hs, ← hba] at hab
  exact sub_eq_sub_iff_sub_eq_sub.mp hab)

#print axioms SwapDifferenceCancellation

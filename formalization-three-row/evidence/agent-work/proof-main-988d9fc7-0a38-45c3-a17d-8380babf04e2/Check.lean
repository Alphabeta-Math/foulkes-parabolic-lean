import TauCeti.RepresentationTheory.Symmetric.FrobeniusCharacteristic
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Bialternant
import TauCeti.RepresentationTheory.Induction.Permutation
import TauCeti.RepresentationTheory.Induction.FiniteDimensional.Adjunction
import TauCeti.GroupTheory.Perm.WreathProduct.Basic
import FoulkesThreeRow.GaussianProductMultiplicity
import FoulkesThreeRow.TwoRowRectangleChainDecomposition
import FoulkesThreeRow.QIntegerProductDecomposition
import FoulkesThreeRow.GaussianRectangleEnumeration

set_option maxHeartbeats 2000000

namespace FoulkesBlockFourProof

open Polynomial
open scoped BigOperators

noncomputable section

private abbrev QPoly := Polynomial ℚ
private abbrev QFrac := FractionRing QPoly
private abbrev XQ : QPoly := Polynomial.X

private def gaussianInt : ℕ → ℕ → Polynomial ℤ :=
  Nat.rec (motive := fun _ => Nat → Polynomial Int)
    (fun
      | 0 => 1
      | _ + 1 => 0)
    (fun _ previous => fun
      | 0 => 1
      | k + 1 => previous k + (Polynomial.X : Polynomial Int) ^ (k + 1) * previous (k + 1))

private def gaussian (u v : ℕ) : QPoly :=
  Polynomial.map (Int.castRingHom ℚ) (gaussianInt u v)

private abbrev embed := algebraMap QPoly QFrac
private abbrev q : QFrac := embed XQ

private def qInteger (s : ℕ) : QPoly :=
  ∑ i ∈ Finset.range s, XQ ^ i

private def pochhammer (s : ℕ) : QFrac :=
  ∏ i ∈ Finset.range s, (1 - q ^ (i + 1))

private theorem factor_ne_zero (i : ℕ) (hi : 0 < i) : 1 - q ^ i ≠ 0 := by
  apply sub_ne_zero.mpr
  intro h
  have he : (1 : QPoly) = XQ ^ i := IsFractionRing.injective QPoly QFrac (by
    simpa only [map_one, map_pow] using h)
  have hc := congrArg (fun p : QPoly => p.coeff i) he
  simp [coeff_one, hi.ne'] at hc

private theorem pochhammer_ne_zero (s : ℕ) : pochhammer s ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ => factor_ne_zero (i + 1) (Nat.succ_pos _)

private theorem prod_succ (f : ℕ → QFrac) (s : ℕ) :
    (∏ i ∈ Finset.range s, f (i + 1)) = ∏ i ∈ Finset.Icc 1 s, f i := by
  simpa only [Nat.Ico_zero_eq_range, Nat.zero_add, Finset.Ico_add_one_right_eq_Icc] using
    Finset.prod_Ico_add' f 0 s 1

-- Corollary 6 uses Gaussian symmetry implicitly. Section 1's product, supplied
-- by GaussianRectangleEnumeration.1, proves it after clearing the two prefixes.
private theorem cleared_gaussian (v w : ℕ) :
    embed (gaussian (w + v) v) * (pochhammer v * pochhammer w) =
      pochhammer (w + v) := by
  have h : embed (gaussian (w + v) v) =
      ∏ i ∈ Finset.Icc 1 v, (1 - q ^ (w + v - v + i)) / (1 - q ^ i) :=
    GaussianRectangleEnumeration.1 (w + v) v (by omega)
  rw [Nat.add_sub_cancel, Finset.prod_div_distrib, ← prod_succ, ← prod_succ] at h
  have hsplit : pochhammer (w + v) =
      pochhammer w * ∏ i ∈ Finset.range v, (1 - q ^ (w + (i + 1))) := by
    simp only [pochhammer, Finset.prod_range_add, Nat.add_assoc]
  rw [← show pochhammer v = (∏ i ∈ Finset.range v, (1 - q ^ (i + 1))) from rfl] at h
  calc
    _ = (embed (gaussian (w + v) v) * pochhammer v) * pochhammer w := by rw [mul_assoc]
    _ = (∏ i ∈ Finset.range v, (1 - q ^ (w + (i + 1)))) * pochhammer w := by
      rw [h, div_mul_cancel₀ _ (pochhammer_ne_zero v)]
    _ = pochhammer (w + v) := (mul_comm _ _).trans hsplit.symm

private theorem gaussian_flip (v w : ℕ) :
    gaussian (w + v) v = gaussian (w + v) w := by
  apply IsFractionRing.injective QPoly QFrac
  apply mul_right_cancel₀ (mul_ne_zero (pochhammer_ne_zero v) (pochhammer_ne_zero w))
  calc
    _ = pochhammer (w + v) := cleared_gaussian v w
    _ = _ := by simpa only [Nat.add_comm v w, mul_comm (pochhammer w) (pochhammer v)]
      using (cleared_gaussian w v).symm

private def chainTerm (c j : ℕ) : QPoly :=
  XQ ^ (2 * j) * qInteger (2 * c - 4 * j + 1)

-- Corollary 6, step 1. The earlier FullTwoRowEndpoint receipt checks the
-- full chain statement. The registered TwoRowRectangleChainDecomposition
-- now supplies its final conjunct with the identical Gaussian recursion.
-- It gives the rank generating sum for every c, including c = b - 3 and c = b.
private theorem chain_expansion (c : ℕ) :
    gaussian (c + 2) 2 = ∑ j ∈ Finset.range (c / 2 + 1), chainTerm c j :=
  (TwoRowRectangleChainDecomposition c).2.2

-- Corollary 6, steps 2–3. Apply the two-factor q-integer identity and
-- telescope with the first difference. The past-end monomial has degree
-- strictly greater than n because i ≤ min L M and n is in the first half.
private theorem centered_coeff (s L M n : ℕ) (hhalf : 2 * n ≤ 2 * s + L + M) :
    ((1 - XQ) * (XQ ^ s * (qInteger (L + 1) * qInteger (M + 1)))).coeff n =
      if 0 ≤ (n : ℤ) - (s : ℤ) ∧ (n : ℤ) - (s : ℤ) ≤ min (L : ℤ) (M : ℤ)
        then 1 else 0 := by
  have hsplit : qInteger (L + 1) * qInteger (M + 1) =
      ∑ i ∈ Finset.Icc 0 (min L M), XQ ^ i * qInteger (L + M - 2 * i + 1) :=
    QIntegerProductDecomposition L M
  rw [hsplit, Finset.mul_sum, Finset.mul_sum, Polynomial.finsetSum_coeff]
  calc
    _ = ∑ i ∈ Finset.Icc 0 (min L M), (if n = s + i then 1 else 0 : ℚ) := by
      apply Finset.sum_congr rfl
      intro i hi
      have hiMin := (Finset.mem_Icc.mp hi).2
      have hiL : i ≤ L := le_trans hiMin (min_le_left _ _)
      have hiM : i ≤ M := le_trans hiMin (min_le_right _ _)
      have hgeom : qInteger (L + M - 2 * i + 1) * (1 - XQ) =
          1 - XQ ^ (L + M - 2 * i + 1) :=
        geom_sum_mul_neg XQ _
      have hpast : n ≠ s + i + (L + M - 2 * i + 1) := by omega
      have htelescopes :
          (1 - XQ) * (XQ ^ s * (XQ ^ i * qInteger (L + M - 2 * i + 1))) =
            XQ ^ (s + i) - XQ ^ (s + i + (L + M - 2 * i + 1)) := by
        rw [← mul_assoc (XQ ^ s) (XQ ^ i), ← pow_add,
          mul_left_comm, mul_comm (1 - XQ), hgeom, mul_sub, mul_one, ← pow_add]
      rw [htelescopes, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
        Polynomial.coeff_X_pow, ite_eq_right hpast, sub_zero]
    _ = _ := by
      let t : ℤ := (n : ℤ) - (s : ℤ)
      change _ = (if 0 ≤ t ∧ t ≤ min (L : ℤ) (M : ℤ) then 1 else 0)
      by_cases ht : 0 ≤ t
      · have htest (i : ℕ) : (n = s + i) ↔ (t.toNat = i) := by
          dsimp only [t] at ht ⊢
          omega
        have hrange : t.toNat ≤ min L M ↔ t ≤ min (L : ℤ) (M : ℤ) := by
          simp only [le_min_iff]
          omega
        simp only [htest, Finset.sum_ite_eq, Finset.mem_Icc, zero_le, true_and, ht, hrange]
      · have htest (i : ℕ) : n ≠ s + i := by
          dsimp only [t] at ht
          omega
        simp [htest, ht]

private def admissible (b r : ℕ) (p : ℕ × ℕ) : Prop :=
  let t : ℤ := (r : ℤ) - 2 - 2 * (p.1 : ℤ) - 2 * (p.2 : ℤ)
  0 ≤ t ∧ t ≤ min (2 * (b : ℤ) - 6 - 4 * (p.1 : ℤ)) (2 * (b : ℤ) - 4 * (p.2 : ℤ))

private instance (b r : ℕ) : DecidablePred (admissible b r) :=
  fun p => by unfold admissible; infer_instance

private def indices (b : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range ((b - 3) / 2 + 1)) ×ˢ (Finset.range (b / 2 + 1))

-- Corollary 6, step 4. The range hypotheses justify all natural lengths.
-- Compare the starting degrees with the signed residual in the reviewed filter.
private theorem pair_coeff (b r : ℕ) (hb : 4 ≤ b) (hr : 2 ≤ r)
    (hupper : r ≤ 2 * b - 1) (p : ℕ × ℕ) (hp : p ∈ indices b) :
    ((1 - XQ) * (chainTerm (b - 3) p.1 * chainTerm b p.2)).coeff (r - 2) =
      if admissible b r p then 1 else 0 := by
  obtain ⟨hj, hk⟩ := Finset.mem_product.mp hp
  have hj' : 2 * p.1 ≤ b - 3 := by have := Finset.mem_range.mp hj; omega
  have hk' : 2 * p.2 ≤ b := by have := Finset.mem_range.mp hk; omega
  let s := 2 * p.1 + 2 * p.2
  let L := 2 * (b - 3) - 4 * p.1
  let M := 2 * b - 4 * p.2
  have hhalf : 2 * (r - 2) ≤ 2 * s + L + M := by
    dsimp only [s, L, M]
    omega
  have hpoly : chainTerm (b - 3) p.1 * chainTerm b p.2 =
      XQ ^ s * (qInteger (L + 1) * qInteger (M + 1)) := by
    dsimp only [chainTerm, s, L, M]
    rw [pow_add, mul_mul_mul_comm]
  let t : ℤ := ((r - 2 : ℕ) : ℤ) - (s : ℤ)
  have hfilter : (0 ≤ t ∧ t ≤ min (L : ℤ) (M : ℤ)) ↔ admissible b r p := by
    unfold admissible
    simp only [le_min_iff]
    dsimp only [t, s, L, M]
    omega
  rw [hpoly, centered_coeff s L M (r - 2) hhalf]
  change (if 0 ≤ t ∧ t ≤ min (L : ℤ) (M : ℤ) then 1 else 0) = _
  simp only [hfilter]

-- Corollary 6, step 4 continued. Summing the indicators over the original
-- product of ranges counts the reviewed filter via Finset.sum_boole.
private theorem product_coeff (b r : ℕ) (hb : 4 ≤ b) (hr : 2 ≤ r)
    (hupper : r ≤ 2 * b - 1) :
    ((1 - XQ) * gaussian (b - 1) 2 * gaussian (b + 2) b).coeff (r - 2) =
      ((indices b).filter (admissible b r)).card := by
  have hleft : gaussian (b - 1) 2 =
      ∑ j ∈ Finset.range ((b - 3) / 2 + 1), chainTerm (b - 3) j := by
    simpa only [show b - 3 + 2 = b - 1 by omega] using chain_expansion (b - 3)
  have hright : gaussian (b + 2) b =
      ∑ k ∈ Finset.range (b / 2 + 1), chainTerm b k := by
    rw [← show 2 + b = b + 2 by omega, gaussian_flip b 2, Nat.add_comm 2 b]
    exact chain_expansion b
  rw [mul_assoc, hleft, hright, Finset.sum_mul]
  simp only [Finset.mul_sum, Polynomial.finsetSum_coeff]
  rw [← Finset.sum_product _ _ (fun p : ℕ × ℕ =>
    ((1 - XQ) * (chainTerm (b - 3) p.1 * chainTerm b p.2)).coeff (r - 2))]
  exact (Finset.sum_congr rfl (pair_coeff b r hb hr hupper)).trans
    (Finset.sum_boole (admissible b r) (indices b))

end

end FoulkesBlockFourProof

theorem BlockSizeFourPairCount : (
∀ (b r : Nat) (hb : 4 ≤ b) (hr : 2 ≤ r) (hupper : r ≤ 2 * b - 1),
  let N := 4 * b
  let first := N - r - 2
  let shape : Nat.Partition N :=
    Nat.Partition.ofSums N (↑[first, r, 2] : Multiset Nat) (by
      simp only [Multiset.sum_coe, List.sum_cons, List.sum_nil, add_zero]
      dsimp only [first, N]
      omega)
  let G := Equiv.Perm (Fin N)
  let reindex : Fin b × Fin 4 ≃ Fin N :=
    Equiv.trans finProdFinEquiv (finCongr (Nat.mul_comm b 4))
  let H : Subgroup G :=
    MonoidHom.range (MonoidHom.comp (MulEquiv.toMonoidHom (Equiv.permCongrHom reindex))
      (TauCeti.WreathProduct.imprimitiveToPerm (Equiv.Perm (Fin 4)) (Fin b) (Fin 4)))
  let F : FDRep Complex G :=
    TauCeti.indFDRep (S := H) (FDRep.of (Representation.trivial Complex ↥H Complex))
  let pairs : Finset (Nat × Nat) :=
    Finset.filter (fun p : Nat × Nat =>
      let t : Int := (r : Int) - 2 - 2 * (p.1 : Int) - 2 * (p.2 : Int)
      0 ≤ t ∧ t ≤ Min.min (2 * (b : Int) - 6 - 4 * (p.1 : Int))
        (2 * (b : Int) - 4 * (p.2 : Int)))
      (Finset.product (Finset.range ((b - 3) / 2 + 1)) (Finset.range (b / 2 + 1)))
  Module.finrank Complex (Quiver.Hom (TauCeti.spechtModuleℂ shape) F) = Finset.card pairs
) :=
(by
  -- Alphabeta Math, three-row-two.pdf, p. 4, §4, Corollary 6.
  -- The proof is unnumbered there. The comments label its steps in order:
  -- 1. Two-row chains. 2. Specialization and the q-integer product.
  -- 3. First-half coefficient. 4. The pair count.
  --
  -- The multiplicity supplier uses the corrected third weights from §2.
  -- Dörfler–Ikenmeyer–Panova, 18 March 2020 NSF preprint, Prop. 4.5
  -- (PDF p. 10), gives [a]_q for the repeated third-weight-one contribution.
  -- A repeated second coordinate j contributes q^(2*j), giving [a]_(q^2).
  -- At a = b = 4 and shape (11,3,2), §5 computes the six Weyl terms as
  -- 14 - 10 - 9 + 5 + 4 - 3 = 1, whereas the propagated formula in
  -- Prop. 4.8 (PDF p. 12) gives 3. The registered Theorem 1 already uses
  -- the corrected count. Preprint: https://par.nsf.gov/servlets/purl/10173796
  intro b r hb hr hupper N first shape G reindex H F pairs
  let m := Module.finrank Complex (Quiver.Hom (TauCeti.spechtModuleℂ shape) F)
  change m = pairs.card
  apply (Nat.cast_inj (R := ℂ)).mp
  let toComplex := Polynomial.map (Rat.castHom ℂ)
  let product := (1 - FoulkesBlockFourProof.XQ) *
    FoulkesBlockFourProof.gaussian (b - 1) 2 * FoulkesBlockFourProof.gaussian (b + 2) b
  -- Corollary 6, step 2. Theorem 1 at a = 4 uses the same Specht and
  -- induced modules. Its shape bound follows from r ≤ 2b - 1.
  have hbound : 2 * r + 2 ≤ 4 * b := by omega
  have hm := GaussianProductMultiplicity 4 b r (by decide) hb hr hbound
  change (m : ℂ) =
    ((1 - (Polynomial.X : Polynomial ℂ)) * toComplex (FoulkesBlockFourProof.gaussian (b - 1) 2) *
      toComplex (FoulkesBlockFourProof.gaussian (4 + b - 2) b)).coeff (r - 2) at hm
  rw [show 4 + b - 2 = b + 2 by omega] at hm
  -- Base change commutes with coefficient extraction, so the count can
  -- be computed in ℚ[X] and transported to the complex dimension formula.
  have hmap : (toComplex product).coeff (r - 2) = (pairs.card : ℂ) := by
    change (Polynomial.map (Rat.castHom ℂ) product).coeff (r - 2) = _
    rw [Polynomial.coeff_map]
    have hc : product.coeff (r - 2) = (pairs.card : ℚ) :=
      FoulkesBlockFourProof.product_coeff b r hb hr hupper
    rw [hc, map_natCast]
  calc
    (m : ℂ) = (toComplex product).coeff (r - 2) := by
      simpa only [toComplex, product, Polynomial.map_mul, Polynomial.map_sub,
        Polynomial.map_one, Polynomial.map_X] using hm
    _ = (pairs.card : ℂ) := hmap)

#print axioms BlockSizeFourPairCount

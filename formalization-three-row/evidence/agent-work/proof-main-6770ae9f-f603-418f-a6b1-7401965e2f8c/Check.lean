import TauCeti.RepresentationTheory.Symmetric.FrobeniusCharacteristic
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Bialternant
import TauCeti.RepresentationTheory.Induction.Permutation
import TauCeti.RepresentationTheory.Induction.FiniteDimensional.Adjunction
import TauCeti.GroupTheory.Perm.WreathProduct.Basic
import FoulkesThreeRow.UnorderedCoordinatePairGeneratingFunction
import FoulkesThreeRow.LowThirdWeightFormulas
import FoulkesThreeRow.SixTermWeylExpansion
import FoulkesThreeRow.GaussianRectangleEnumeration
import FoulkesThreeRow.WeylAlternation

set_option maxHeartbeats 2000000

namespace FoulkesRepeatedThirdWeightProof

open Polynomial

noncomputable section

private abbrev q : Polynomial ℚ := X

private def gaussianInt : ℕ → ℕ → Polynomial ℤ :=
  Nat.rec (motive := fun _ => Nat → Polynomial ℤ)
    (fun | 0 => 1 | _ + 1 => 0)
    (fun _ previous => fun
      | 0 => 1
      | k + 1 => previous k + (X : Polynomial ℤ) ^ (k + 1) * previous (k + 1))

private def gaussian (u v : ℕ) : Polynomial ℚ := map (Int.castRingHom ℚ) (gaussianInt u v)

private def weakPairs (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun p => p.1 ≤ p.2)

private def pairTerm {n : ℕ} (p : Fin n × Fin n) : Polynomial ℚ :=
  q ^ (p.1.val + p.2.val)

private def weakSum (n : ℕ) : Polynomial ℚ := ∑ p ∈ weakPairs n, pairTerm p

-- §2, Lemma 2, third-weight-two step. Split the weak pairs on equality.
-- The diagonal term has degree j+j. In the strict part use the inverse
-- direction of (j,k) ↦ (j,k−1) to express the sum as X times a weak sum.
private theorem weak_split (n : ℕ) :
    weakSum (n + 1) =
      (∑ j ∈ Finset.range (n + 1), q ^ (j + j)) + q * weakSum n := by
  unfold weakSum
  rw [← Finset.sum_filter_add_sum_filter_not (weakPairs (n + 1))
    (fun p : Fin (n + 1) × Fin (n + 1) => p.1 = p.2) pairTerm]
  congr 1
  · symm
    refine Finset.sum_bij (fun j hj =>
      let i : Fin (n + 1) := ⟨j, Finset.mem_range.mp hj⟩
      (i, i)) ?_ ?_ ?_ ?_
    · intro j hj
      simp [weakPairs]
    · intro i hi j hj h
      exact congrArg (fun p : Fin (n + 1) × Fin (n + 1) => p.1.val) h
    · intro p hp
      have he : p.1 = p.2 := (Finset.mem_filter.mp hp).2
      refine ⟨p.1.val, Finset.mem_range.mpr p.1.isLt, ?_⟩
      exact Prod.ext rfl he
    · intros
      rfl
  · rw [Finset.mul_sum]
    symm
    refine Finset.sum_bij (fun p _ => (p.1.castSucc, p.2.succ)) ?_ ?_ ?_ ?_
    · intro p hp
      have h : p.1.val ≤ p.2.val := (Finset.mem_filter.mp hp).2
      simp only [weakPairs, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, ?_⟩
      · change p.1.val ≤ p.2.val + 1
        omega
      · intro he
        have hv : p.1.val = p.2.val + 1 := congrArg Fin.val he
        omega
    · intro p _ t _ h
      have h₁ : p.1.val = t.1.val :=
        congrArg (fun z : Fin (n + 1) × Fin (n + 1) => z.1.val) h
      have h₂ : p.2.val + 1 = t.2.val + 1 :=
        congrArg (fun z : Fin (n + 1) × Fin (n + 1) => z.2.val) h
      exact Prod.ext (Fin.ext h₁) (Fin.ext (Nat.add_right_cancel h₂))
    · intro p hp
      have hle : p.1.val ≤ p.2.val := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
      have hne : p.1.val ≠ p.2.val := fun h =>
        (Finset.mem_filter.mp hp).2 (Fin.ext h)
      have h₂ := p.2.isLt
      refine ⟨(⟨p.1.val, by omega⟩, ⟨p.2.val - 1, by omega⟩), ?_, ?_⟩
      · simp only [weakPairs, Finset.mem_filter, Finset.mem_univ, true_and]
        change p.1.val ≤ p.2.val - 1
        omega
      · refine Prod.ext (Fin.ext rfl) ?_
        apply Fin.ext
        change p.2.val - 1 + 1 = p.2.val
        omega
    · intro p _
      change q * q ^ (p.1.val + p.2.val) = q ^ (p.1.val + (p.2.val + 1))
      rw [← Nat.add_assoc, pow_succ', mul_comm q]

-- The registered weak-pair theorem has a ≥ 4. The smaller rectangle for
-- a = 4 has width two, so its six terms are checked directly.
private theorem weak_three : weakSum 3 = gaussian 4 2 := by
  classical
  have step (n k : ℕ) :
      gaussianInt (n + 1) (k + 1) =
        gaussianInt n k + (X : Polynomial ℤ) ^ (k + 1) * gaussianInt n (k + 1) := rfl
  have bottom (n : ℕ) : gaussianInt n 0 = 1 := by cases n <;> rfl
  have zero (k : ℕ) : gaussianInt 0 (k + 1) = 0 := rfl
  unfold weakSum weakPairs pairTerm gaussian
  rw [Finset.sum_filter, ← Finset.univ_product_univ, Finset.sum_product]
  simp [Fin.sum_univ_succ, step, bottom, zero]
  ring

private theorem weak_gaussian (a : ℕ) (ha : 4 ≤ a) :
    weakSum a = gaussian (a + 1) 2 := by
  exact (UnorderedCoordinatePairGeneratingFunction a 4 ha (by decide)).2.2.2.1

private theorem gaussian_split (a : ℕ) (ha : 4 ≤ a) :
    gaussian (a + 1) 2 =
      (∑ j ∈ Finset.range a, q ^ (j + j)) + q * gaussian a 2 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show a ≠ 0 by omega)
  have hn : weakSum n = gaussian (n + 1) 2 := by
    by_cases h : 4 ≤ n
    · exact weak_gaussian n h
    · have h3 : n = 3 := by omega
      subst n
      exact weak_three
  rw [← weak_gaussian (n + 1) ha, weak_split, hn]

end

end FoulkesRepeatedThirdWeightProof

theorem RepeatedThirdWeightCorrection : (
∀ (a b : Nat), 4 ≤ a → 4 ≤ b →
  let N := a * b
  let G := Equiv.Perm (Fin N)
  let reindex : Fin b × Fin a ≃ Fin N :=
    Equiv.trans finProdFinEquiv (finCongr (Nat.mul_comm b a))
  let H : Subgroup G :=
    MonoidHom.range (MonoidHom.comp (MulEquiv.toMonoidHom (Equiv.permCongrHom reindex))
      (TauCeti.WreathProduct.imprimitiveToPerm (Equiv.Perm (Fin a)) (Fin b) (Fin a)))
  let F : FDRep Complex G :=
    TauCeti.indFDRep (S := H) (FDRep.of (Representation.trivial Complex ↥H Complex))
  let χ := TauCeti.ClassFunction.ofFDRep F
  let characteristic (σ : Type) [Fintype σ] : MvPolynomial σ Complex :=
    letI : DecidableEq σ := Classical.decEq σ
    Finset.sum Finset.univ (fun shape : Nat.Partition N =>
      TauCeti.ClassFunction.characterPairing
        (TauCeti.ClassFunction.ofFDRep (TauCeti.spechtModuleℂ shape)) χ •
        TauCeti.schurPoly σ Complex shape)
  let monomialWeight (c s : Int) : Complex :=
    let i := (N : Int) - s - c
    if 0 ≤ i ∧ 0 ≤ s ∧ 0 ≤ c then
      AddMonoidAlgebra.coeff (characteristic (Fin 3))
        (Finsupp.single (0 : Fin 3) (Int.toNat i) +
          Finsupp.single (1 : Fin 3) (Int.toNat s) + Finsupp.single (2 : Fin 3) (Int.toNat c))
    else 0
  let thirdWeight (c : Int) : Polynomial Complex :=
    Finset.sum (Finset.range (N + 1)) (fun s =>
      Polynomial.monomial s (monomialWeight c (s : Int)))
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
  let P : Nat → Nat → Polynomial Rat := fun n c => gaussian (c + n) n
  let toComplex := Polynomial.map (Rat.castHom Complex)
  let repeated : Polynomial Rat :=
    Finset.sum (Finset.range a) (fun j => q ^ (j + j))
  let printedThirdWeightTwo : Polynomial Rat :=
    qInteger q a * P (b - 2) a + qInteger q (a - 1) * P (b - 1) a +
      q * gaussian a 2 * P (b - 2) a
  let printedIndividual : Polynomial Rat :=
    (q - q ^ 2) * printedThirdWeightTwo +
      (q ^ 2 - 1) * (qInteger q a * P (b - 1) a) + (1 - q) * P b a
  let printedMinusCorrect : Polynomial Rat :=
    (qInteger q a - qInteger (q ^ 2) a) * P (b - 2) a
  repeated = qInteger (q ^ 2) a ∧
    toComplex printedThirdWeightTwo - thirdWeight 2 = toComplex printedMinusCorrect ∧
    ∀ (r : Nat) (hr : 2 ≤ r) (hbound : 2 * r + 2 ≤ a * b),
      let first := N - r - 2
      let shape : Nat.Partition N :=
        Nat.Partition.ofSums N (↑[first, r, 2] : Multiset Nat) (by
          simp only [Multiset.sum_coe, List.sum_cons, List.sum_nil, add_zero]
          dsimp only [first, N]
          omega)
      let multiplicity : Nat :=
        Module.finrank Complex (Quiver.Hom (TauCeti.spechtModuleℂ shape) F)
      (AddMonoidAlgebra.coeff (toComplex printedIndividual) (r + 1)) -
          (multiplicity : Complex) =
        AddMonoidAlgebra.coeff (toComplex ((1 - q) * printedMinusCorrect)) r
) :=
(
by
  classical
  intro a b ha hb N G reindex H F χ characteristic monomialWeight thirdWeight q qInteger
    gaussianInt gaussian P toComplex repeated printedThirdWeightTwo printedIndividual
    printedMinusCorrect
  -- Alphabeta Math, §2, Lemma 2. Use the actual low-weight polynomials of
  -- the induced representation. The weak-pair enumeration already incorporates
  -- the rectangle coefficient theorem. The strict-pair bijection above shifts
  -- the degree by one; the diagonal has degree j+j.
  have hrepeat : repeated = qInteger (q ^ 2) a := by
    change (∑ j ∈ Finset.range a, q ^ (j + j)) = ∑ j ∈ Finset.range a, (q ^ 2) ^ j
    apply Finset.sum_congr rfl
    intro j _
    rw [← pow_mul, two_mul]
  have hgaussian : gaussian (a + 1) 2 = qInteger (q ^ 2) a + q * gaussian a 2 := by
    rw [← hrepeat]
    exact FoulkesRepeatedThirdWeightProof.gaussian_split a ha
  have hweights : thirdWeight 0 = toComplex (P b a) ∧
      thirdWeight 1 = toComplex (qInteger q a * P (b - 1) a) ∧
      thirdWeight 2 =
        toComplex (qInteger q (a - 1) * P (b - 1) a + gaussian (a + 1) 2 * P (b - 2) a) :=
    LowThirdWeightFormulas a b ha hb
  -- §5 source correction, Dörfler–Ikenmeyer–Panova, 18 March 2020 NSF
  -- preprint, PDF pp. 10 and 12 (https://par.nsf.gov/servlets/purl/10173796).
  -- In Proposition 4.5 a doubled monomial with second exponent j contributes
  -- X^(2*j) by multiplication. The displayed [a]_X accounts for X^j instead.
  -- Subtracting the corrected term gives the polynomial error below. This is
  -- the individual-formula error passed to Proposition 4.8 in that version.
  -- The source uses n=a and d=b and writes the Gaussian rectangle factors
  -- with the complementary lower index.
  have herr : toComplex printedThirdWeightTwo - thirdWeight 2 =
      toComplex printedMinusCorrect := by
    rw [hweights.2.2]
    dsimp only [toComplex]
    rw [← Polynomial.map_sub]
    congr 1
    change (qInteger q a * P (b - 2) a + qInteger q (a - 1) * P (b - 1) a +
        q * gaussian a 2 * P (b - 2) a) -
          (qInteger q (a - 1) * P (b - 1) a + gaussian (a + 1) 2 * P (b - 2) a) =
      (qInteger q a - qInteger (q ^ 2) a) * P (b - 2) a
    rw [hgaussian]
    ring
  refine ⟨hrepeat, herr, ?_⟩
  intro r hr hbound first shape multiplicity
  let Xc : Polynomial ℂ := Polynomial.X
  let actual := (1 - Xc) * (Xc * thirdWeight 2 - (Xc + 1) * thirdWeight 1 + thirdWeight 0)
  -- §2, Lemma 3. The registered Weyl theorem groups the six signed terms
  -- from SixTermWeylExpansion in polynomial degree r+1. Its partition
  -- and induced module agree
  -- definitionally with the endpoint, and it uses the supplied r bounds.
  have hweyl : (multiplicity : ℂ) = actual.coeff (r + 1) :=
    WeylAlternation a b r ha hb hr hbound
  have hprinted : toComplex printedIndividual =
      (1 - Xc) * (Xc * toComplex printedThirdWeightTwo -
        (Xc + 1) * thirdWeight 1 + thirdWeight 0) := by
    rw [hweights.1, hweights.2.1]
    change Polynomial.map (Rat.castHom ℂ)
        ((q - q ^ 2) * printedThirdWeightTwo +
          (q ^ 2 - 1) * (qInteger q a * P (b - 1) a) + (1 - q) * P b a) = _
    dsimp only [q, Xc, toComplex]
    simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul,
      Polynomial.map_pow, Polynomial.map_one, Polynomial.map_X]
    ring
  have hdiff : toComplex printedIndividual - actual =
      Xc * toComplex ((1 - q) * printedMinusCorrect) := by
    rw [hprinted]
    have hmap : toComplex ((1 - q) * printedMinusCorrect) =
        (1 - Xc) * (toComplex printedThirdWeightTwo - thirdWeight 2) := by
      rw [herr]
      change Polynomial.map (Rat.castHom ℂ) ((1 - q) * printedMinusCorrect) =
        (1 - Xc) * Polynomial.map (Rat.castHom ℂ) printedMinusCorrect
      simp only [q, Xc, Polynomial.map_mul, Polynomial.map_sub,
        Polynomial.map_one, Polynomial.map_X]
    rw [hmap]
    dsimp only [actual]
    ring
  -- §5, Proposition 4.8 propagation. The difference is X times the mapped
  -- first difference of the Proposition 4.5 error, so read degree r+1 at r.
  change (toComplex printedIndividual).coeff (r + 1) - (multiplicity : ℂ) =
    (toComplex ((1 - q) * printedMinusCorrect)).coeff r
  rw [hweyl, ← Polynomial.coeff_sub, hdiff, Polynomial.coeff_X_mul]
)

#print axioms RepeatedThirdWeightCorrection

import TauCeti.RepresentationTheory.Symmetric.FrobeniusCharacteristic
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Bialternant
import TauCeti.RepresentationTheory.Induction.Permutation
import TauCeti.RepresentationTheory.Induction.FiniteDimensional.Adjunction
import TauCeti.GroupTheory.Perm.WreathProduct.Basic
import FoulkesThreeRow.UnorderedIntersectionTripleWeights
import FoulkesThreeRow.GaussianRectangleEnumeration
import FoulkesThreeRow.UnorderedCoordinatePairGeneratingFunction

set_option maxHeartbeats 2000000

namespace FoulkesLowThirdWeightProof

open scoped BigOperators

noncomputable section

private abbrev Triple (a : ℕ) :=
  {t : Fin 3 → Fin (a + 1) // ∑ i, (t i).val = a}

private def gradeSum {α : Type*} (f : α → ℕ) (m : Multiset α) : ℤ :=
  (m.map fun x => (f x : ℤ)).sum

private theorem gradeSum_nonneg {α : Type*} (f : α → ℕ) (m : Multiset α) :
    0 ≤ gradeSum f m := by
  apply Multiset.sum_nonneg
  intro x hx
  obtain ⟨y, _, rfl⟩ := Multiset.mem_map.mp hx
  exact Int.natCast_nonneg _

private theorem gradeSum_cons {α : Type*} (f : α → ℕ) (t : α) (m : Multiset α) :
    gradeSum f (t ::ₘ m) = (f t : ℤ) + gradeSum f m := by
  simp only [gradeSum, Multiset.map_cons, Multiset.sum_cons]

private theorem grade_le_sum {α : Type*} (f : α → ℕ) {m : Multiset α} {t : α}
    (ht : t ∈ m) : (f t : ℤ) ≤ gradeSum f m := by
  obtain ⟨v, rfl⟩ := Multiset.exists_cons_of_mem ht
  rw [gradeSum_cons]
  have := gradeSum_nonneg f v
  omega

private def coordinate {a n : ℕ} (i : Fin 3) (m : Sym (Triple a) n) : ℤ :=
  gradeSum (fun t => (t.val i).val) m.toMultiset

private abbrev Fiber (a n : ℕ) (c : ℤ) :=
  { m : Sym (Triple a) n // coordinate 2 m = c }

private def term {a n : ℕ} (m : Sym (Triple a) n) : Polynomial ℚ :=
  Polynomial.X ^ (coordinate 1 m).toNat

private def fiberPoly (a n : ℕ) (c : ℤ) : Polynomial ℚ :=
  ∑ m ∈ Finset.univ.filter (fun m : Sym (Triple a) n => coordinate 2 m = c), term m

private def qInteger (n : ℕ) : Polynomial ℚ :=
  ∑ j ∈ Finset.range n, Polynomial.X ^ j

private def gaussianInt : ℕ → ℕ → Polynomial ℤ :=
  Nat.rec (motive := fun _ => Nat → Polynomial Int)
    (fun | 0 => 1 | _ + 1 => 0)
    (fun _ previous => fun
      | 0 => 1
      | k + 1 => previous k + (Polynomial.X : Polynomial Int) ^ (k + 1) * previous (k + 1))

private def gaussian (u v : ℕ) : Polynomial ℚ :=
  Polynomial.map (Int.castRingHom ℚ) (gaussianInt u v)

private def P (n a : ℕ) : Polynomial ℚ := gaussian (a + n) n

private theorem second_degree_bound {a b : ℕ} (m : Sym (Triple a) b) :
    (coordinate 1 m).toNat ≤ a * b := by
  have h := Multiset.sum_map_le_sum_map (s := m.toMultiset)
    (fun t : Triple a => ((t.val 1).val : ℤ)) (fun _ => (a : ℤ))
    (fun t _ => by have := (t.val 1).isLt; omega)
  rw [Multiset.map_const', Multiset.sum_replicate, Sym.card_coe, nsmul_eq_mul, mul_comm] at h
  change coordinate 1 m ≤ (a : ℤ) * (b : ℤ) at h
  rw [← Nat.cast_mul] at h
  exact Int.toNat_le.mpr h

-- Alphabeta Math, Section 2, orbit-count step preceding Lemma 2. The input is the exact
-- coefficient formula from UnorderedIntersectionTripleWeights. Group the
-- multiset sum by the second coordinate using its checked finite bound.
private theorem polynomial_of_counts (a b : ℕ) (c : ℤ) (w : ℤ → ℂ)
    (hw : ∀ s : ℤ, w s =
      (Fintype.card {m : Sym (Triple a) b // coordinate 1 m = s ∧ coordinate 2 m = c} : ℂ)) :
    (∑ s ∈ Finset.range (a * b + 1), Polynomial.monomial s (w (s : ℤ))) =
      Polynomial.map (Rat.castHom ℂ) (fiberPoly a b c) := by
  classical
  let S := Finset.univ.filter (fun m : Sym (Triple a) b => coordinate 2 m = c)
  let d (m : Sym (Triple a) b) := (coordinate 1 m).toNat
  let r := Finset.range (a * b + 1)
  have hd : ∀ m ∈ S, d m ∈ r := by
    intro m _
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (second_degree_bound m))
  change (∑ s ∈ r, Polynomial.monomial s (w (s : ℤ))) =
    Polynomial.map (Rat.castHom ℂ) (∑ m ∈ S, (Polynomial.X : Polynomial ℚ) ^ d m)
  simp only [Polynomial.map_sum, Polynomial.map_pow, Polynomial.map_X]
  rw [← Finset.sum_fiberwise_of_maps_to' hd (fun s => (Polynomial.X : Polynomial ℂ) ^ s)]
  apply Finset.sum_congr rfl
  intro s _
  have hf (m : Sym (Triple a) b) :
      m ∈ S.filter (fun m => d m = s) ↔
        coordinate 1 m = (s : ℤ) ∧ coordinate 2 m = c := by
    simp only [S, d, Finset.mem_filter, Finset.mem_univ, true_and]
    have hn : 0 ≤ coordinate 1 m := gradeSum_nonneg _ _
    omega
  rw [hw, Finset.sum_const, ← Fintype.card_of_subtype _ hf, nsmul_eq_mul,
    ← Polynomial.C_mul_X_pow_eq_monomial, map_natCast]

-- Lemma 2, first case (third weight zero). Reuse the padded-rectangle formula checked from
-- GaussianRectangleEnumeration.2 in UnorderedCoordinatePairGeneratingFunction.
-- Its published residual size is (b-2), so instantiate it at n+2.
private theorem weight_zero (a n : ℕ) (ha : 4 ≤ a) (hn : 2 ≤ n) :
    fiberPoly a n 0 = P n a := by
  have h := (UnorderedCoordinatePairGeneratingFunction a (n + 2) ha (by omega)).2.2.2.2.2.1
  exact h

private def second {a : ℕ} (t : Triple a) : ℕ := (t.val 1).val
private def third {a : ℕ} (t : Triple a) : ℕ := (t.val 2).val
private abbrev OneTriple (a : ℕ) := {t : Triple a // third t = 1}

private theorem triple_sum {a : ℕ} (t : Triple a) :
    (t.val 0).val + second t + third t = a := by
  simpa only [Fin.sum_univ_three, second, third] using t.property

private def oneTripleOfSecond (a : ℕ) (j : Fin a) : OneTriple a := by
  have hj := j.isLt
  let t : Fin 3 → Fin (a + 1) :=
    ![⟨a - (j.val + 1), by omega⟩, ⟨j.val, by omega⟩, ⟨1, by omega⟩]
  have ht : ∑ i, (t i).val = a := by
    rw [Fin.sum_univ_three]
    change a - (j.val + 1) + j.val + 1 = a
    omega
  exact ⟨⟨t, ht⟩, rfl⟩

private def oneTripleEquiv (a : ℕ) : OneTriple a ≃ Fin a where
  toFun t := ⟨second t.val, by have := triple_sum t.val; have := t.property; omega⟩
  invFun := oneTripleOfSecond a
  left_inv t := by
    apply Subtype.ext
    apply Subtype.ext
    funext i
    apply Fin.ext
    have hs := triple_sum t.val
    have ht := t.property
    fin_cases i
    · change a - (second t.val + 1) = (t.val.val 0).val
      omega
    · rfl
    · exact ht.symm
  right_inv j := Fin.ext rfl

private theorem total_one_split {α : Type*} (f : α → ℕ) (m : Multiset α)
    (hm : gradeSum f m = 1) :
    ∃ t v, f t = 1 ∧ gradeSum f v = 0 ∧ t ::ₘ v = m := by
  induction m using Multiset.induction_on with
  | empty => simp [gradeSum] at hm
  | cons x u ih =>
    rw [gradeSum_cons] at hm
    have hn := gradeSum_nonneg f u
    by_cases hx : f x = 1
    · exact ⟨x, u, hx, by omega, rfl⟩
    · obtain ⟨t, v, ht, hv, h⟩ := ih (by omega)
      refine ⟨t, x ::ₘ v, ht, ?_, ?_⟩
      · rw [gradeSum_cons, hv]
        omega
      · rw [Multiset.cons_swap, h]

private theorem fiberPoly_eq_sum (a n : ℕ) (c : ℤ) :
    fiberPoly a n c = ∑ m : Fiber a n c, term m.val := by
  exact Finset.sum_subtype _ (fun _ => by simp) _

-- Lemma 2, second case (third weight one). Use the unique third-one entry and the zero fibre of
-- size n. Cons gives the bijection, and the middle-coordinate degree adds.
private theorem weight_one_step (a n : ℕ) :
    fiberPoly a (n + 1) 1 = qInteger a * fiberPoly a n 0 := by
  classical
  let join : OneTriple a × Fiber a n 0 → Fiber a (n + 1) 1 := fun p =>
    ⟨Sym.cons p.1.val p.2.val, by
      change gradeSum third (p.1.val ::ₘ p.2.val.toMultiset) = 1
      rw [gradeSum_cons, p.1.property]
      have h : gradeSum third p.2.val.toMultiset = 0 := p.2.property
      rw [h]
      rfl⟩
  have hjoin : Function.Bijective join := by
    constructor
    · rintro ⟨t, m⟩ ⟨u, v⟩ h
      have hcons : t.val ::ₘ m.val.toMultiset = u.val ::ₘ v.val.toMultiset :=
        congrArg (fun x => x.val.toMultiset) h
      have hm : t.val ∈ u.val ::ₘ v.val.toMultiset := by
        rw [← hcons]
        exact Multiset.mem_cons_self _ _
      have htu : t.val = u.val := by
        rcases Multiset.mem_cons.mp hm with he | he
        · exact he
        · have hle := grade_le_sum third he
          have hv : gradeSum third v.val.toMultiset = 0 := v.property
          have ht := t.property
          omega
      have e : t = u := Subtype.ext htu
      subst u
      exact Prod.ext rfl (Subtype.ext (Sym.ext ((Multiset.cons_inj_right _).mp hcons)))
    · intro m
      have hm : gradeSum third m.val.toMultiset = 1 := m.property
      obtain ⟨t, u, ht, hu, h⟩ := total_one_split third m.val.toMultiset hm
      have hcard : u.card = n := by
        have h' := congrArg Multiset.card h
        rw [Multiset.card_cons, Sym.card_coe] at h'
        omega
      exact ⟨(⟨t, ht⟩, ⟨⟨u, hcard⟩, hu⟩), Subtype.ext (Sym.ext h)⟩
  have hsingle : (∑ t : OneTriple a, (Polynomial.X : Polynomial ℚ) ^ second t.val) =
      qInteger a := by
    rw [qInteger, ← Fin.sum_univ_eq_sum_range]
    exact Fintype.sum_equiv (oneTripleEquiv a) _ _ (fun _ => rfl)
  rw [fiberPoly_eq_sum, fiberPoly_eq_sum a n 0, ← hsingle, Finset.sum_mul_sum,
    ← Fintype.sum_prod_type (fun p : OneTriple a × Fiber a n 0 =>
      (Polynomial.X : Polynomial ℚ) ^ second p.1.val * term p.2.val)]
  symm
  apply Fintype.sum_bijective join hjoin
  intro p
  change (Polynomial.X : Polynomial ℚ) ^ second p.1.val * Polynomial.X ^
    (gradeSum second p.2.val.toMultiset).toNat =
      Polynomial.X ^ (gradeSum second (p.1.val ::ₘ p.2.val.toMultiset)).toNat
  rw [gradeSum_cons, Int.toNat_add (Int.natCast_nonneg _) (gradeSum_nonneg _ _), pow_add]
  rfl

private def thirdCount {a b : ℕ} (k : ℕ) (m : Sym (Triple a) b) : ℕ :=
  (m.toMultiset.filter fun t => third t = k).card

-- Lemma 2, third case (third weight two). Apply the two disjoint patterns supplied by
-- UnorderedCoordinatePairGeneratingFunction. The zero counts differ by one.
-- The sorted-pair polynomial retains j=j at degree 2j, as checked by its
-- diagonal clause. In the inspected 18 March 2020 NSF preprint of
-- Dörfler–Ikenmeyer–Panova, Prop. 4.5 (PDF p. 10) uses [a]_q for this term,
-- and Prop. 4.8 (p. 12) propagates it. Summing q^(2j) gives [a]_(q²).
-- For (a,b,λ)=(4,4,(11,3,2)), Section 5 reports 14−10−9+5+4−3=1,
-- while the printed individual formula gives 3. Lemma 2 already has the
-- correction. The publisher version was inaccessible, and the symmetric
-- error cancels from the swap difference.
-- https://par.nsf.gov/servlets/purl/10173796#page=10
private theorem weight_two (a b : ℕ) (ha : 4 ≤ a) (hb : 4 ≤ b) :
    fiberPoly a b 2 =
      qInteger (a - 1) * P (b - 1) a + gaussian (a + 1) 2 * P (b - 2) a := by
  classical
  let oneTwo (m : Sym (Triple a) b) := thirdCount 2 m = 1 ∧ thirdCount 0 m = b - 1
  let twoOnes (m : Sym (Triple a) b) := thirdCount 1 m = 2 ∧ thirdCount 0 m = b - 2
  obtain ⟨hclass, hOne, _, hPair, _, _, hTwo⟩ :=
    UnorderedCoordinatePairGeneratingFunction a b ha hb
  have hclass' (m : Sym (Triple a) b) : coordinate 2 m = 2 ↔ oneTwo m ∨ twoOnes m :=
    hclass m
  have hs : Finset.univ.filter (fun m : Sym (Triple a) b => coordinate 2 m = 2) =
      Finset.univ.filter oneTwo ∪ Finset.univ.filter twoOnes := by
    ext m
    simpa only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] using hclass' m
  have hd : Disjoint (Finset.univ.filter oneTwo) (Finset.univ.filter twoOnes) := by
    refine Finset.disjoint_left.mpr ?_
    intro m hm hn
    have h1 : thirdCount 0 m = b - 1 := (Finset.mem_filter.mp hm).2.2
    have h2 : thirdCount 0 m = b - 2 := (Finset.mem_filter.mp hn).2.2
    omega
  have h1 : (∑ m ∈ Finset.univ.filter oneTwo, term m) =
      qInteger (a - 1) * P (b - 1) a := hOne
  have h2 : (∑ m ∈ Finset.univ.filter twoOnes, term m) =
      gaussian (a + 1) 2 * P (b - 2) a := hTwo.trans (congrArg (· * P (b - 2) a) hPair)
  rw [fiberPoly, hs, Finset.sum_union hd, h1, h2]

end
end FoulkesLowThirdWeightProof

theorem LowThirdWeightFormulas : (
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
  let qInteger : Nat → Polynomial Rat :=
    fun s => Finset.sum (Finset.range s) (fun j => q ^ j)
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
  thirdWeight 0 = toComplex (P b a) ∧
    thirdWeight 1 = toComplex (qInteger a * P (b - 1) a) ∧
    thirdWeight 2 =
      toComplex (qInteger (a - 1) * P (b - 1) a + gaussian (a + 1) 2 * P (b - 2) a)
) :=
(by
  intro a b ha hb
  dsimp only
  let w := UnorderedIntersectionTripleWeights a b ha hb
  have orbit (c : ℤ) := FoulkesLowThirdWeightProof.polynomial_of_counts a b c _ (w c)
  have h0 := FoulkesLowThirdWeightProof.weight_zero a b ha (by omega)
  have hpred : b - 1 + 1 = b := by omega
  have h1 := FoulkesLowThirdWeightProof.weight_one_step a (b - 1)
  rw [hpred, FoulkesLowThirdWeightProof.weight_zero a (b - 1) ha (by omega)] at h1
  have h2 := FoulkesLowThirdWeightProof.weight_two a b ha hb
  exact ⟨(orbit 0).trans (congrArg (Polynomial.map (Rat.castHom ℂ)) h0),
    (orbit 1).trans (congrArg (Polynomial.map (Rat.castHom ℂ)) h1),
    (orbit 2).trans (congrArg (Polynomial.map (Rat.castHom ℂ)) h2)⟩)

#print axioms UnorderedIntersectionTripleWeights

#print axioms GaussianRectangleEnumeration

#print axioms UnorderedCoordinatePairGeneratingFunction

#print axioms LowThirdWeightFormulas

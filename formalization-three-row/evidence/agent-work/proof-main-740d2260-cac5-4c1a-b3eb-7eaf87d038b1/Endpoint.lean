import TauCeti.RepresentationTheory.Symmetric.FrobeniusCharacteristic
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Bialternant
import TauCeti.RepresentationTheory.Induction.Permutation
import TauCeti.RepresentationTheory.Induction.FiniteDimensional.Adjunction
import TauCeti.GroupTheory.Perm.WreathProduct.Basic

set_option maxHeartbeats 2000000

/-
MIT License

Copyright (c) 2026 Axiom Math.

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.

Source: AxiomMath/QBinomialTrace, revision 78101ae7e977d8c415c05bf7c3aafd548120ca8f.
The checked qbinom and Pochhammer source slice is kept in a local namespace.
-/

namespace GaussianRectangleProof
open Polynomial
/-- Definition 1.  The Gaussian (`q`-)binomial coefficient `qbinom(k,s)` as a
polynomial in `ℤ[q]`.  It is defined by the `q`-Pascal recursion
`[k+1 choose s+1]_q = [k choose s]_q + q^{s+1} · [k choose s+1]_q`, together with
`qbinom(k,0) = 1` and `qbinom(0,s+1) = 0`.  In particular `qbinom(k,s) = 0`
whenever `s > k` (see `qbinom_eq_zero_of_lt`).  For `0 ≤ s ≤ k` this agrees with
`(q;q)_k / ((q;q)_s · (q;q)_{k-s})` (see `qbinom_mul_qqPochhammer`). -/
noncomputable def qbinom : ℕ → ℕ → Polynomial ℤ
  | _, 0 => 1
  | 0, (_ + 1) => 0
  | (k + 1), (s + 1) => qbinom k s + (X : Polynomial ℤ) ^ (s + 1) * qbinom k (s + 1)
termination_by k s => (k, s)

/-- The `q`-Pochhammer symbol `(q;q)_n = ∏_{j=0}^{n-1} (1 - q^{j+1})` as a
polynomial in `ℤ[q]`. -/
noncomputable def qqPochhammer (n : ℕ) : Polynomial ℤ :=
  ∏ i ∈ Finset.range n, (1 - (X : Polynomial ℤ) ^ (i + 1))

/-! ### Correctness statements for the definitions

Since `qbinom` is defined by a recursion rather than directly as the Pochhammer
quotient, we record its characterizing properties. -/

/-- `qbinom(k,s) = 0` whenever `s > k`. -/
theorem qbinom_eq_zero_of_lt (k s : ℕ) (h : k < s) : qbinom k s = 0 := by
  induction k generalizing s with
  | zero =>
    match s with
    | 0 => omega
    | s + 1 => simp [qbinom]
  | succ n ih =>
    match s with
    | 0 => omega
    | s + 1 =>
      simp only [qbinom]
      have h1 : n < s := by omega
      have h2 : n < s + 1 := by omega
      rw [ih s h1, ih (s + 1) h2]
      simp

/-- `qqPochhammer 0 = 1`. -/
theorem qqPochhammer_zero : qqPochhammer 0 = 1 := by
  simp [qqPochhammer]

/-- Recursion for `qqPochhammer`: `(q;q)_{n+1} = (q;q)_n · (1 - X^{n+1})`. -/
theorem qqPochhammer_succ (n : ℕ) :
    qqPochhammer (n + 1) = qqPochhammer n * (1 - (X : Polynomial ℤ) ^ (n + 1)) := by
  simp only [qqPochhammer, Finset.prod_range_succ]

/-- The diagonal value: `qbinom k k = 1`. -/
theorem qbinom_self (k : ℕ) : qbinom k k = 1 := by
  induction k with
  | zero => simp [qbinom]
  | succ n ih =>
    simp only [qbinom]
    rw [ih, qbinom_eq_zero_of_lt n (n + 1) (by omega)]
    ring

/-- The Gaussian binomial identity: for `s ≤ k`,
`qbinom(k,s) · (q;q)_s · (q;q)_{k-s} = (q;q)_k`. -/
theorem qbinom_mul_qqPochhammer (k s : ℕ) (h : s ≤ k) :
    qbinom k s * (qqPochhammer s * qqPochhammer (k - s)) = qqPochhammer k := by
  induction k generalizing s with
  | zero =>
    interval_cases s
    simp [qbinom, qqPochhammer_zero]
  | succ k ih =>
    match s with
    | 0 =>
      simp only [qbinom, Nat.sub_zero, qqPochhammer_zero, one_mul]
    | t + 1 =>
      -- s = t+1 ≤ k+1, so t ≤ k.
      have ht : t ≤ k := by omega
      rcases Nat.lt_or_ge t k with htk | htk
      · -- 1 ≤ s = t+1 ≤ k : main case, both IH at t and t+1 apply
        have ht1 : t + 1 ≤ k := by omega
        -- q-Pascal: qbinom (k+1)(t+1) = qbinom k t + X^(t+1) * qbinom k (t+1)
        -- index shifts
        have hsub1 : (k + 1) - (t + 1) = k - t := by omega
        have hkt_pos : 1 ≤ k - t := by omega
        have hsub2 : k - t = (k - (t + 1)) + 1 := by omega
        have hexp : (t + 1) + (k - t) = k + 1 := by omega
        -- IH at t: qbinom k t * (P_t * P_{k-t}) = P_k
        have IHt := ih t (by omega)
        -- IH at t+1: qbinom k (t+1) * (P_{t+1} * P_{k-(t+1)}) = P_k
        have IHt1 := ih (t + 1) ht1
        -- q-Pascal for qbinom (k+1)(t+1)
        have hpascal : qbinom (k + 1) (t + 1)
            = qbinom k t + (X : Polynomial ℤ) ^ (t + 1) * qbinom k (t + 1) := by
          simp only [qbinom]
        -- P_{t+1} = P_t * (1 - X^{t+1})
        have hPt1 := qqPochhammer_succ t
        -- P_{k-t} = P_{k-(t+1)} * (1 - X^{k-t})   (via hsub2)
        have hPkt : qqPochhammer (k - t)
            = qqPochhammer (k - (t + 1)) * (1 - (X : Polynomial ℤ) ^ (k - t)) := by
          conv_lhs => rw [hsub2]
          rw [qqPochhammer_succ]
          rw [show k - (t + 1) + 1 = k - t by omega]
        -- P_{k+1} = P_k * (1 - X^{k+1})
        have hPk1 := qqPochhammer_succ k
        -- exponent identity: X^(t+1) * X^(k-t) = X^(k+1)
        have hpow : (X : Polynomial ℤ) ^ (t + 1) * (X : Polynomial ℤ) ^ (k - t)
            = (X : Polynomial ℤ) ^ (k + 1) := by
          rw [← pow_add, hexp]
        -- Rewrite IH facts so their Pochhammer terms match the expanded goal.
        rw [hPkt] at IHt
        rw [hPt1] at IHt1
        rw [hsub1, hpascal, hPk1, hPt1]
        conv_lhs => rw [hPkt]
        -- Now close with a linear combination of the (rewritten) IH facts and hpow.
        linear_combination (1 - (X : Polynomial ℤ) ^ (t + 1)) * IHt
          + (X : Polynomial ℤ) ^ (t + 1) * (1 - (X : Polynomial ℤ) ^ (k - t)) * IHt1
          - qqPochhammer k * hpow
      · -- t = k, so s = k+1 (diagonal)
        have : t = k := by omega
        subst this
        -- qbinom (k+1)(k+1) = 1, P_{k+1-(k+1)} = P_0 = 1
        rw [qbinom_self]
        simp only [Nat.sub_self, qqPochhammer_zero, mul_one, one_mul]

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

end GaussianRectangleProof

namespace GaussianRectangleProof
open Multiset

private def rect (b a n : ℕ) : Finset (Nat.Partition n) :=
  (Nat.Partition.restricted n (· ≤ a)).filter (fun p => p.parts.card ≤ b)

private theorem mem_rect {b a n : ℕ} {p : Nat.Partition n} :
    p ∈ rect b a n ↔ p.parts.card ≤ b ∧ ∀ i ∈ p.parts, i ≤ a := by
  simp [rect, Nat.Partition.restricted, and_comm]

/-
Section 1 states the rectangle enumeration used in Lemma 2 for third
weight zero and in Corollary 6 for weak pairs. We keep the coordinator's
zero-padding argument in the multiset representation of partitions.
A partition of length at most b has a zero in b+1 slots. Removing that
zero is the identity on the underlying positive parts. A partition of
length b+1 loses one from each slot and ofSums erases the residual zeros.

Equal entries retain their multiplicity. In the inspected 18 March 2020
Dörfler–Ikenmeyer–Panova NSF preprint, Proposition 4.5 (p. 10) uses [a]_q
for two copies of a third-weight-one monomial. A repeated middle exponent
j has sum j+j, giving [a]_(q²). As Section 5 reports, at a=b=4 and
λ=(11,3,2) the six weight counts give 14−10−9+5+4−3=1, while the
preprint's Proposition 4.8 (p. 12) gives 3. The multiset counts here have
the convention used in the repaired Lemma 2.
-/
private theorem sum_succ (s : Multiset ℕ) :
    (s.map Nat.succ).sum = s.sum + s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons i s ih =>
    simp only [map_cons, sum_cons, ih, card_cons, Nat.succ_eq_add_one]
    omega

private theorem succ_pred_parts {n : ℕ} (p : Nat.Partition n) :
    (p.parts.map Nat.pred).map Nat.succ = p.parts := by
  have h : p.parts.map (Nat.succ ∘ Nat.pred) = p.parts.map id :=
    Multiset.map_congr rfl fun i hi => Nat.succ_pred_eq_of_pos (p.parts_pos hi)
  simpa only [Multiset.map_map, Multiset.map_id] using h

private theorem card_le_size {n : ℕ} (p : Nat.Partition n) : p.parts.card ≤ n := by
  have h := congrArg Multiset.sum (succ_pred_parts p)
  rw [sum_succ, card_map, p.parts_sum] at h
  omega

private def lower {b n : ℕ} (p : Nat.Partition n) (hp : p.parts.card = b) :
    Nat.Partition (n - b) :=
  Nat.Partition.ofSums _ (p.parts.map Nat.pred) (by
    have h := congrArg Multiset.sum (succ_pred_parts p)
    rw [sum_succ, card_map, hp, p.parts_sum] at h
    omega)

private def pad {n : ℕ} (b : ℕ) (p : Nat.Partition n) : Multiset ℕ :=
  p.parts + replicate (b - p.parts.card) 0

private theorem card_pad {b n : ℕ} (p : Nat.Partition n) (hp : p.parts.card ≤ b) :
    (pad b p).card = b := by
  simpa [pad] using Nat.add_sub_of_le hp

private def raise {b n : ℕ} (hn : b ≤ n) (p : Nat.Partition (n - b))
    (hp : p.parts.card ≤ b) : Nat.Partition n where
  parts := (pad b p).map Nat.succ
  parts_pos := by
    intro i hi
    obtain ⟨j, _, rfl⟩ := Multiset.mem_map.mp hi
    exact Nat.succ_pos j
  parts_sum := by
    rw [sum_succ, card_pad p hp]
    simp [pad, p.parts_sum, Nat.sub_add_cancel hn]

private theorem lower_mem {b a n : ℕ} {p : Nat.Partition n}
    (hp : p ∈ rect b (a + 1) n) (hc : p.parts.card = b) :
    lower p hc ∈ rect b a (n - b) := by
  rw [mem_rect] at hp ⊢
  change ((p.parts.map Nat.pred).filter (· ≠ 0)).card ≤ b ∧
    ∀ i ∈ (p.parts.map Nat.pred).filter (· ≠ 0), i ≤ a
  constructor
  · exact (Multiset.card_le_card (Multiset.filter_le _ _)).trans (by simp [hc])
  · intro i hi
    obtain ⟨j, hj, rfl⟩ := Multiset.mem_map.mp (Multiset.mem_filter.mp hi).1
    apply Nat.le_of_succ_le_succ
    rw [Nat.succ_pred_eq_of_pos (p.parts_pos hj)]
    exact hp.2 j hj

private theorem raise_mem {b a n : ℕ} (hn : b ≤ n) {p : Nat.Partition (n - b)}
    (hp : p ∈ rect b a (n - b)) :
    raise hn p (mem_rect.mp hp).1 ∈
      (rect b (a + 1) n).filter (fun p => p.parts.card = b) := by
  have hc := card_pad p (mem_rect.mp hp).1
  refine Finset.mem_filter.mpr ⟨mem_rect.mpr ⟨?_, ?_⟩, ?_⟩
  · simpa [raise] using hc.le
  · intro i hi
    obtain ⟨j, hj, rfl⟩ := Multiset.mem_map.mp hi
    rcases Multiset.mem_add.mp hj with hj | hj
    · exact Nat.succ_le_succ ((mem_rect.mp hp).2 j hj)
    · have hzero := Multiset.eq_of_mem_replicate hj
      omega
  · simpa [raise] using hc

private theorem pad_lower {b n : ℕ} (p : Nat.Partition n) (hc : p.parts.card = b) :
    pad b (lower p hc) = p.parts.map Nat.pred := by
  let s := p.parts.map Nat.pred
  change s.filter (· ≠ 0) + replicate (b - (s.filter (· ≠ 0)).card) 0 = s
  have hs : s.card = b := by simp [s, hc]
  have hsplit := Multiset.filter_add_not (· ≠ (0 : ℕ)) s
  have hzero : s.filter (fun i => ¬ i ≠ 0) =
      replicate (s.filter (fun i => ¬ i ≠ 0)).card 0 := by
    apply Multiset.eq_replicate_card.mpr
    intro i hi
    exact not_not.mp (Multiset.mem_filter.mp hi).2
  have hcard := congrArg Multiset.card hsplit
  rw [Multiset.card_add, hs] at hcard
  have hcount : b - (s.filter (· ≠ 0)).card =
      (s.filter (fun i => ¬ i ≠ 0)).card := by omega
  rw [hcount, ← hzero, hsplit]

private theorem lower_raise {b n : ℕ} (hn : b ≤ n) (p : Nat.Partition (n - b))
    (hp : p.parts.card ≤ b) (hc : (raise hn p hp).parts.card = b) :
    lower (raise hn p hp) hc = p := by
  apply Nat.Partition.ext
  change (((pad b p).map Nat.succ).map Nat.pred).filter (· ≠ 0) = p.parts
  rw [Multiset.map_map]
  change ((pad b p).map id).filter (· ≠ 0) = p.parts
  rw [Multiset.map_id, pad, Multiset.filter_add]
  have hparts : p.parts.filter (· ≠ 0) = p.parts :=
    Multiset.filter_eq_self.mpr fun _ hi => (p.parts_pos hi).ne'
  have hzeros : (replicate (b - p.parts.card) (0 : ℕ)).filter (· ≠ 0) = 0 := by
    exact Multiset.filter_eq_nil.mpr fun _ hi hne => hne (Multiset.eq_of_mem_replicate hi)
  rw [hparts, hzeros, add_zero]

private theorem card_full {b a n : ℕ} (hn : b ≤ n) :
    ((rect b (a + 1) n).filter (fun p => p.parts.card = b)).card =
      (rect b a (n - b)).card := by
  refine Finset.card_bij'
    (fun p hp => lower p (Finset.mem_filter.mp hp).2)
    (fun p hp => raise hn p (mem_rect.mp hp).1) ?_ ?_ ?_ ?_
  · intro p hp
    exact lower_mem (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2
  · intro p hp
    exact raise_mem hn hp
  · intro p hp
    apply Nat.Partition.ext
    change (pad b (lower p (Finset.mem_filter.mp hp).2)).map Nat.succ = p.parts
    rw [pad_lower, succ_pred_parts]
  · intro p hp
    exact lower_raise hn p (mem_rect.mp hp).1 _

private theorem card_rect_succ (b a n : ℕ) :
    (rect (b + 1) (a + 1) n).card = (rect b (a + 1) n).card +
      if b + 1 ≤ n then (rect (b + 1) a (n - (b + 1))).card else 0 := by
  let s := rect (b + 1) (a + 1) n
  have hshort : s.filter (fun p => p.parts.card ≤ b) = rect b (a + 1) n := by
    ext p
    simp only [s, Finset.mem_filter, mem_rect]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1.trans (Nat.le_succ b), h.2⟩, h.1⟩⟩
  have hfull : s.filter (fun p => ¬ p.parts.card ≤ b) =
      s.filter (fun p => p.parts.card = b + 1) := by
    ext p
    simp only [s, Finset.mem_filter, mem_rect]
    constructor
    · intro ⟨h, hnb⟩
      refine ⟨h, ?_⟩
      have := h.1
      omega
    · intro ⟨h, he⟩
      exact ⟨h, by omega⟩
  have hsplit := Finset.card_filter_add_card_filter_not (s := s)
    (fun p : Nat.Partition n => p.parts.card ≤ b)
  rw [hshort, hfull] at hsplit
  change s.card = _
  rw [← hsplit]
  by_cases hn : b + 1 ≤ n
  · rw [ite_eq_left hn, card_full hn]
  · have hempty : (s.filter (fun p => p.parts.card = b + 1)) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro p hp
      have he := (Finset.mem_filter.mp hp).2
      have hle := card_le_size p
      omega
    rw [ite_eq_right hn, hempty, Finset.card_empty]

private theorem card_rect_thin (b a n : ℕ) (h : b = 0 ∨ a = 0) :
    (rect b a n).card = if n = 0 then 1 else 0 := by
  by_cases hn : n = 0
  · subst n
    rw [ite_eq_left rfl]
    have he : rect b a 0 = {Nat.Partition.indiscrete 0} := by
      ext p
      simp [mem_rect, Subsingleton.elim p (Nat.Partition.indiscrete 0)]
    rw [he, Finset.card_singleton]
  · rw [ite_eq_right hn]
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p hp
    have hempty : p.parts = 0 := by
      rcases h with rfl | rfl
      · exact Multiset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (mem_rect.mp hp).1)
      · apply Multiset.eq_zero_of_forall_notMem
        intro i hi
        exact (p.parts_pos hi).not_ge ((mem_rect.mp hp).2 i hi)
    exact hn (by simpa [hempty] using p.parts_sum.symm)

end GaussianRectangleProof

namespace GaussianRectangleProof
open Polynomial

private theorem coeff_rectangle (b a n : ℕ) :
    (qbinom (a + b) b).coeff n = ((rect b a n).card : ℤ) := by
  induction a generalizing b n with
  | zero =>
    rw [Nat.zero_add, qbinom_self, card_rect_thin _ _ _ (Or.inr rfl)]
    by_cases hn : n = 0 <;> simp [coeff_one, hn]
  | succ a iha =>
    induction b generalizing n with
    | zero =>
      rw [qbinom, card_rect_thin _ _ _ (Or.inl rfl)]
      by_cases hn : n = 0 <;> simp [coeff_one, hn]
    | succ b ihb =>
      have hpascal : qbinom ((a + 1) + (b + 1)) (b + 1) =
          qbinom ((a + 1) + b) b +
            (X : Polynomial ℤ) ^ (b + 1) * qbinom (a + (b + 1)) (b + 1) := by
        rw [show (a + 1) + (b + 1) = ((a + 1) + b) + 1 by omega, qbinom]
        exact congrArg (fun z => qbinom ((a + 1) + b) b +
          (X : Polynomial ℤ) ^ (b + 1) * qbinom z (b + 1)) (by omega)
      rw [hpascal, coeff_add, Polynomial.coeff_X_pow_mul', ihb, iha, card_rect_succ]
      by_cases hn : b + 1 ≤ n <;> simp [hn]

private theorem rational_coeff_rectangle (b a n : ℕ) :
    AddMonoidAlgebra.coeff (Polynomial.map (Int.castRingHom ℚ) (qbinom (a + b) b)) n =
      ((rect b a n).card : ℚ) := by
  rw [Polynomial.coeff_map, coeff_rectangle]
  norm_cast

private theorem endpoint_proof :
    (∀ u v : ℕ, v ≤ u →
      liftZ (qbinom u v) =
        ∏ i ∈ Finset.Icc 1 v, (1 - q ^ (u - v + i)) / (1 - q ^ i)) ∧
    (∀ b a n : ℕ,
      AddMonoidAlgebra.coeff
        (Polynomial.map (Int.castRingHom ℚ) (qbinom (a + b) b)) n =
        ((rect b a n).card : ℚ)) :=
  ⟨product_formula, rational_coeff_rectangle⟩

end GaussianRectangleProof

theorem GaussianRectangleEnumeration : (
let _qInteger : Nat → Polynomial Rat :=
  fun s => Finset.sum (Finset.range s) (fun i => (Polynomial.X : Polynomial Rat) ^ i)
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
let P : Nat → Nat → Polynomial Rat :=
  fun b a => gaussian (a + b) b
let embed := algebraMap (Polynomial Rat) (FractionRing (Polynomial Rat))
let q := embed Polynomial.X
(∀ u v : Nat, v ≤ u →
  embed (gaussian u v) =
    Finset.prod (Finset.Icc 1 v) (fun i => (1 - q ^ (u - v + i)) / (1 - q ^ i))) ∧
(∀ b a n : Nat,
  AddMonoidAlgebra.coeff (P b a) n =
    (Finset.card
      (Finset.filter (fun p : Nat.Partition n => Multiset.card (Nat.Partition.parts p) ≤ b)
        (Nat.Partition.restricted n (fun i => i ≤ a))) : Rat))
) :=
(by
  -- The endpoint fixes Nat.rec; only its defining equations are needed for the adapter.
  dsimp only
  rw [GaussianRectangleProof.rec_eq_qbinom]
  exact GaussianRectangleProof.endpoint_proof)

#print axioms GaussianRectangleEnumeration

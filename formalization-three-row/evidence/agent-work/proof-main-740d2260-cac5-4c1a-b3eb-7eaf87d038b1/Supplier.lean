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


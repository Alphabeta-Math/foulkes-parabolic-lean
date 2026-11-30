
/-
Alphabeta Math, §2, proof of Lemma 2, third-weight cases 0, 1 and 2.
For the weight-two case we make the article's splitting explicit as an
equivalence of finite types. This proves the weighted products directly,
including the existence and uniqueness of the weakly increasing pair.
The configuration already consists of the multisets in the reviewed
endpoint. UnorderedIntersectionTripleWeights supplies their character
interpretation upstream. No character hypothesis is needed in this count.

The exact rectangle coefficient supplier is GaussianRectangleEnumeration.2.
Its q-Pascal polynomial is definitionally the Nat.rec polynomial here. The
supplier carries the connection to AxiomMath/QBinomialTrace, revision
78101ae7e977d8c415c05bf7c3aafd548120ca8f (MIT).
https://github.com/AxiomMath/QBinomialTrace/blob/78101ae7e977d8c415c05bf7c3aafd548120ca8f/QBinomialTrace/solution.lean#L47-L249

The inspected 18 March 2020 NSF preprint of Dörfler–Ikenmeyer–Panova,
Proposition 4.5 (PDF p. 10), uses [a]_q for repetition, and Proposition 4.8
(PDF p. 12) propagates it. Two copies with middle coordinate j have degree
j+j, so the repeated contribution uses [a]_(q²). For (a,b,λ)=(4,4,(11,3,2)),
the article's six direct counts yield 14-10-9+5+4-3=1, while the printed
individual formula yields 3. The diagonal proof below follows the already
corrected Lemma 2. The scope is the inspected preprint's individual formulas.
https://par.nsf.gov/servlets/purl/10173796#page=10
-/
private theorem endpoint (a b : ℕ) (ha : 4 ≤ a) (hb : 4 ≤ b) :
    (∀ s : Sym (Triple a) b, coordinate a b 2 s = 2 ↔
      hasPattern a b 2 1 s ∨ hasPattern a b 1 2 s) ∧
    (∑ s ∈ Finset.univ.filter (hasPattern a b 2 1), term a b s) =
      (∑ j ∈ Finset.range (a - 1), q ^ j) * gaussian (a + (b - 1)) (b - 1) ∧
    (∀ s : Sym (Triple a) b, hasPattern a b 1 2 s →
      ∃! p : Fin a × Fin a, p ∈ pairSet a ∧
        (keep third 1 s.toMultiset).map second = Multiset.ofList [p.1.val, p.2.val]) ∧
    pairPoly a = gaussian (a + 1) 2 ∧
    (∀ j : Fin a, pairTerm (j, j) = q ^ (2 * j.val)) ∧
    (∑ s ∈ Finset.univ.filter (fun s : Sym (Triple a) (b - 2) => coordinate a (b - 2) 2 s = 0),
      term a (b - 2) s) = gaussian (a + (b - 2)) (b - 2) ∧
    (∑ s ∈ Finset.univ.filter (hasPattern a b 1 2), term a b s) =
      pairPoly a * gaussian (a + (b - 2)) (b - 2) := by
  refine ⟨classify_two a b hb, ?_, unique_pair a b ha, pair_gaussian a ha,
    ?_, zero_weight_sum a (b - 2), ?_⟩
  · rw [sum_pattern a b 2 1 (by decide) (by omega), single_weight a ha]
  · intro j
    change q ^ (j.val + j.val) = q ^ (2 * j.val)
    rw [two_mul]
  · rw [sum_pattern a b 1 2 (by decide) (by omega), pair_weight a ha]

by
  classical
  intro Label Branch Tree nodeRule isKohTree leafLabels admissible a b r ha hb hr hab D t
  -- Article §3 and the first step of Theorem 5. Apply the finite-tree and shift clauses
  -- of KohTreeExpansion at the two root types. Its validity predicate agrees
  -- definitionally with the ordered child rule checked in KohTreeType.
  -- Article §5 records the 2020 NSF preprint defect in Dörfler–Ikenmeyer–Panova,
  -- Prop. 4.5 (p. 10) and Prop. 4.8 (p. 12). A repeated third-weight-one monomial
  -- contributes q^(2j) at second weight j, giving [a] at q². For a = b = 4 and
  -- λ = (11,3,2) the six weight terms give 14 - 10 - 9 + 5 + 4 - 3 = 1, versus
  -- the printed value 3. Article Lemma 2 incorporates the correction.
  -- https://par.nsf.gov/servlets/purl/10173796
  obtain ⟨firstTrees, firstSpec, firstShift, _⟩ := KohTreeExpansion (b - 3) 2 (by decide)
  obtain ⟨secondTrees, secondSpec, secondShift, _⟩ := KohTreeExpansion (a - 2) b (by omega)
  let treePairs : Finset (Tree × Tree) := firstTrees.product secondTrees
  have pairShift (p : {p // p ∈ treePairs}) :
      ∃ s : Nat, 2 * (s : Int) + ((leafLabels p.1.1 ++ leafLabels p.1.2).sum : Int) = D := by
    obtain ⟨hfirst, hsecond⟩ := Finset.mem_product.mp p.2
    obtain ⟨s₁, hs₁⟩ := firstShift _ hfirst
    obtain ⟨s₂, hs₂⟩ := secondShift _ hsecond
    -- The expansion forgets leaf order. The depth-first list has the same sum
    -- by structural induction, so the two natural shifts give the required δ.
    change 2 * s₁ + (MarkedKohTreePairsProof.unorderedLabels p.1.1).sum = (b - 3) * 2 at hs₁
    change 2 * s₂ + (MarkedKohTreePairsProof.unorderedLabels p.1.2).sum = (a - 2) * b at hs₂
    refine ⟨s₁ + s₂, ?_⟩
    change 2 * ((s₁ + s₂ : Nat) : Int) +
      ((MarkedKohTreePairsProof.orderedLabels p.1.1 ++
        MarkedKohTreePairsProof.orderedLabels p.1.2).sum : Int) = (a * b : Nat) - 6
    rw [List.sum_append, MarkedKohTreePairsProof.orderedLabels_sum,
      MarkedKohTreePairsProof.orderedLabels_sum]
    have h₁ : 2 * (s₁ : Int) + ((MarkedKohTreePairsProof.unorderedLabels p.1.1).sum : Int) =
        ((b - 3 : Nat) : Int) * 2 := by exact_mod_cast hs₁
    have h₂ : 2 * (s₂ : Int) + ((MarkedKohTreePairsProof.unorderedLabels p.1.2).sum : Int) =
        ((a - 2 : Nat) : Int) * b := by exact_mod_cast hs₂
    push_cast [Nat.cast_sub (show 3 ≤ b by omega), Nat.cast_sub (show 2 ≤ a by omega)] at h₁ h₂ ⊢
    linarith
  let labels (p : {p // p ∈ treePairs}) := leafLabels p.1.1 ++ leafLabels p.1.2
  let shift (p : {p // p ∈ treePairs}) := Classical.choose (pairShift p)
  have shiftSpec (p : {p // p ∈ treePairs}) :
      2 * Int.ofNat (shift p) + Int.ofNat (labels p).sum = D :=
    Classical.choose_spec (pairShift p)
  let markRule (p : {p // p ∈ treePairs}) (marks : List Int) :=
    marks.length = (labels p).length ∧ marks.head? = some 0 ∧
    marks.getLast? = some (t - (shift p : Int)) ∧
    ∀ i : Nat, i + 1 < (labels p).length →
      let k := marks.getD i 0
      let next := marks.getD (i + 1) 0
      k ≤ next ∧
        next - k ≤ min (Int.ofNat (List.sum (List.take (i + 1) (labels p))) - 2 * k)
          (Int.ofNat ((labels p).getD (i + 1) 0))
  have rule_iff (p : {p // p ∈ treePairs}) (marks : List Int) :
      markRule p marks ↔ admissible (labels p) marks D t := by
    constructor
    · rintro ⟨hlen, hhead, hlast, hstep⟩
      exact ⟨hlen, hhead, ⟨shift p, shiftSpec p, hlast⟩, hstep⟩
    · rintro ⟨hlen, hhead, ⟨s, hs, hlast⟩, hstep⟩
      have heq : s = shift p := by
        have hcenter : 2 * Int.ofNat s + Int.ofNat (labels p).sum =
            2 * Int.ofNat (shift p) + Int.ofNat (labels p).sum :=
          (show 2 * Int.ofNat s + Int.ofNat (labels p).sum = D from hs).trans (shiftSpec p).symm
        apply Int.ofNat.inj
        linarith only [hcenter]
      exact ⟨hlen, hhead, heq ▸ hlast, hstep⟩
  -- Article §3 marking inequalities and Theorem 5's negative-target case.
  -- Each mark is between zero and the last mark, which is at most t.
  -- Use finite coordinate functions to enumerate lists, then apply the exact
  -- marking rule as a filter. The same membership proof covers an empty fibre.
  let fibre (p : {p // p ∈ treePairs}) :=
    (MarkedKohTreePairsProof.boundedLists (labels p).length t).filter (markRule p)
  have mem_fibre (p : {p // p ∈ treePairs}) (marks : List Int) :
      marks ∈ fibre p ↔ admissible (labels p) marks D t := by
    change marks ∈ (MarkedKohTreePairsProof.boundedLists (labels p).length t).filter
      (markRule p) ↔ admissible (labels p) marks D t
    rw [Finset.mem_filter, ← rule_iff]
    refine ⟨And.right, fun h => ⟨?_, h⟩⟩
    obtain ⟨hlen, hhead, hlast, hstep⟩ := h
    rw [← hlen]
    apply MarkedKohTreePairsProof.mem_boundedLists
    apply MarkedKohTreePairsProof.markBounds hhead hlast
    · intro i hi
      exact (hstep i (hlen ▸ hi)).1
    · omega
  let tagged (p : {p // p ∈ treePairs}) : Finset (Tree × Tree × List Int) :=
    (fibre p).image (fun marks => (p.1.1, p.1.2, marks))
  -- Article Theorem 5's final finiteness step. Index fibres by the product of
  -- the two finite tree sets. Membership preserves both tree positions.
  refine ⟨treePairs.attach.biUnion tagged, ?_⟩
  intro first second marks
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨p, _, hp⟩
    change (first, second, marks) ∈ (fibre p).image (fun m => (p.1.1, p.1.2, m)) at hp
    obtain ⟨m, hm, heq⟩ := Finset.mem_image.mp hp
    injection heq with firstEq restEq
    injection restEq with secondEq marksEq
    subst first
    subst second
    subst marks
    obtain ⟨hfirst, hsecond⟩ := Finset.mem_product.mp p.2
    exact ⟨(firstSpec _).mp hfirst, (secondSpec _).mp hsecond, (mem_fibre p _).mp hm⟩
  · rintro ⟨hfirst, hsecond, hm⟩
    let p : {p // p ∈ treePairs} :=
      ⟨(first, second), Finset.mem_product.mpr ⟨(firstSpec _).mpr hfirst, (secondSpec _).mpr hsecond⟩⟩
    refine ⟨p, Finset.mem_attach _ _, ?_⟩
    exact Finset.mem_image.mpr ⟨marks, (mem_fibre p marks).mpr hm, rfl⟩

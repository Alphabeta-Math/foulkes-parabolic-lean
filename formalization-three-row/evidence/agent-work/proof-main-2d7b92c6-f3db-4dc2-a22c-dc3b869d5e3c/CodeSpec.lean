import Code

namespace KohGapProof

def codeOrder (a b : Nat × Int) : Prop :=
  b.1 ≤ a.1 ∧ (b.1 = a.1 → a.2 ≤ b.2)

theorem codeOrder_trans {a b c : Nat × Int} (hab : codeOrder a b) (hbc : codeOrder b c) :
    codeOrder a c := by
  refine ⟨hbc.1.trans hab.1, ?_⟩
  intro hc
  have hab' : b.1 = a.1 := by have := hab.1; have := hbc.1; omega
  have hbc' : c.1 = b.1 := hc.trans hab'.symm
  exact (hab.2 hab').trans (hbc.2 hbc')

theorem pairwise_next {p : Nat × Int} {cs : Code} :
    (p :: cs).Pairwise codeOrder ↔ cs.Pairwise codeOrder ∧ nextValid p.1 p.2 cs := by
  cases cs with
  | nil => simp [nextValid]
  | cons x xs =>
    constructor
    · intro h
      obtain ⟨h₁, h₂⟩ := List.pairwise_cons.mp h
      exact ⟨h₂, h₁ x (List.mem_cons_self ..)⟩
    · rintro ⟨h, hnext⟩
      apply List.pairwise_cons.mpr
      refine ⟨?_, h⟩
      have hx : codeOrder p x := hnext
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hx
      · exact codeOrder_trans hx ((List.pairwise_cons.mp h).1 y hy)

def cutMass (cs : Code) (j : Nat) : Nat :=
  (cs.map fun p => min j p.1).sum

def width (l : Nat) (cs : Code) (j : Nat) : Int :=
  (j : Int) * ((l : Int) + 1) - 2 * (cutMass cs j : Int)

structure ClosedCode (l k : Nat) (cs : Code) : Prop where
  mass : (cs.map Prod.fst).sum = k
  ordered : cs.Pairwise codeOrder
  bounded : ∀ p ∈ cs, 0 < p.1 ∧ 0 ≤ p.2 ∧ p.2 ≤ width l cs p.1

theorem width_drop (l : Nat) {p : Nat × Int} {cs : Code} {j : Nat} (h : j ≤ p.1) :
    width (l + 2) (p :: cs) j = width l cs j := by
  unfold width cutMass
  simp only [List.map_cons, List.sum_cons, min_eq_left h, Nat.cast_add, Nat.cast_ofNat]
  ring

theorem width_head {l k : Nat} {p : Nat × Int} {cs : Code}
    (ho : (p :: cs).Pairwise codeOrder) (hm : ((p :: cs).map Prod.fst).sum = k) :
    width l (p :: cs) p.1 = vacancy l k p.1 := by
  have hMass : cutMass (p :: cs) p.1 = k := by
    unfold cutMass
    rw [← hm]
    congr 1
    apply List.map_congr_left
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · simp
    · exact min_eq_right ((List.pairwise_cons.mp ho).1 q hq).1
  simp only [width, hMass, vacancy]

theorem empty_of_positive_sum_zero {cs : Code} (h : (cs.map Prod.fst).sum = 0)
    (hp : ∀ p ∈ cs, 0 < p.1) : cs = [] := by
  cases cs with
  | nil => rfl
  | cons p cs =>
    have hx := hp p (List.mem_cons_self ..)
    simp only [List.map_cons, List.sum_cons] at h
    omega

theorem closedCode_iff {l k : Nat} {cs : Code} : codeValid l k cs ↔ ClosedCode l k cs := by
  induction cs generalizing l k with
  | nil =>
    rw [codeValid]
    exact ⟨fun h => ⟨h.symm, List.Pairwise.nil, by simp⟩, fun h => h.mass.symm⟩
  | cons p cs ih =>
    rw [codeValid.eq_def]
    dsimp only
    constructor
    · rintro ⟨hp, hpk, hr, hb, ht⟩
      cases l with
      | zero => exact False.elim ht
      | succ a =>
        cases a with
        | zero =>
          obtain ⟨rfl, hm, hr0⟩ := ht
          have ho : [p].Pairwise codeOrder := by simp
          have hmass : ([p].map Prod.fst).sum = k := by simpa using hm
          refine ⟨hmass, ho, ?_⟩
          intro q hq
          have he : q = p := by simpa using hq
          subst q
          rw [width_head ho hmass]
          exact ⟨hp, hr, hb⟩
        | succ a =>
          obtain ⟨hc, hn⟩ := ht
          have hs := ih.mp hc
          have ho := pairwise_next.mpr ⟨hs.ordered, hn⟩
          have hmass : ((p :: cs).map Prod.fst).sum = k := by
            simp only [List.map_cons, List.sum_cons, hs.mass]
            omega
          refine ⟨hmass, ho, ?_⟩
          intro q hq
          rcases List.mem_cons.mp hq with rfl | hq
          · rw [width_head ho hmass]
            exact ⟨hp, hr, hb⟩
          · rw [width_drop a ((List.pairwise_cons.mp ho).1 q hq).1]
            exact hs.bounded q hq
    · intro hs
      have hpk : p.1 ≤ k := by
        have hh := hs.mass
        simp only [List.map_cons, List.sum_cons] at hh
        omega
      have ⟨hp, hr, hb⟩ := hs.bounded p (List.mem_cons_self ..)
      rw [width_head hs.ordered hs.mass] at hb
      refine ⟨hp, hpk, hr, hb, ?_⟩
      cases l with
      | zero =>
        have hp' : (0 : Int) < p.1 := by exact_mod_cast hp
        have hk' : (p.1 : Int) ≤ k := by exact_mod_cast hpk
        simp only [vacancy, Nat.cast_zero, zero_add, mul_one] at hb
        omega
      | succ a =>
        cases a with
        | zero =>
          have hk' : (p.1 : Int) ≤ k := by exact_mod_cast hpk
          have he : p.1 = k := by
            unfold vacancy at hb
            norm_num at hb
            omega
          have hr0 : p.2 = 0 := by
            unfold vacancy at hb
            norm_num [he] at hb
            omega
          have hz : (cs.map Prod.fst).sum = 0 := by
            have hh := hs.mass
            simp only [List.map_cons, List.sum_cons, he] at hh
            omega
          exact ⟨empty_of_positive_sum_zero hz (fun q hq =>
            (hs.bounded q (List.mem_cons_of_mem _ hq)).1), he, hr0⟩
        | succ a =>
          have pp := pairwise_next.mp hs.ordered
          refine ⟨ih.mpr ⟨?_, pp.1, ?_⟩, pp.2⟩
          · have hMass := hs.mass
            simp only [List.map_cons, List.sum_cons] at hMass
            omega
          · intro q hq
            have hh := hs.bounded q (List.mem_cons_of_mem _ hq)
            rw [width_drop a ((List.pairwise_cons.mp hs.ordered).1 q hq).1] at hh
            exact hh

end KohGapProof

#print axioms KohGapProof.closedCode_iff

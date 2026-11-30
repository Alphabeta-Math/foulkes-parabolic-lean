import Histogram

namespace KohGapProof

-- Codes record deletion data in order. Within a fixed spread, the coordinates
-- increase because the coordinate of the next deletion is the current limit.
-- With just one remaining gap of positive mass m, the sole entry (m,0)
-- represents it. This handles the full-deletion convention in Zeilberger §6.
abbrev Code := List (Nat × Int)

def nextValid (m : Nat) (r : Int) : Code → Prop
  | [] => True
  | (m', r') :: _ => m' ≤ m ∧ (m' = m → r ≤ r')

def vacancy (l k m : Nat) : Int := (m : Int) * ((l : Int) + 1) - 2 * (k : Int)

def codeValid (l k : Nat) (cs : Code) : Prop :=
  match cs with
  | [] => k = 0
  | p :: cs =>
    let m := p.1
    let r := p.2
    0 < m ∧ m ≤ k ∧ 0 ≤ r ∧ r ≤ vacancy l k m ∧
    match l with
    | 0 => False
    | 1 => cs = [] ∧ m = k ∧ r = 0
    | a + 2 => codeValid a (k - m) cs ∧ nextValid m r cs
termination_by structural cs

def realize (l : Nat) (cs : Code) : List Int :=
  match cs with
  | [] => List.replicate l 0
  | (m, r) :: cs =>
    match l with
    | 0 => []
    | 1 => [m]
    | a + 2 => insertPair m 0 r (realize a cs)
termination_by structural cs

def codeRank : Code → Int
  | [] => 0
  | (_, r) :: cs => codeRank cs + 2 * ((cs.map Prod.fst).sum : Int) + r

theorem capped_nonneg {m v : Int} {xs : List Int} (hc : Capped m v xs) :
    ∀ x ∈ xs, 0 ≤ x := by
  induction xs generalizing v with
  | nil => simp
  | cons x xs ih =>
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact capped_prev hc.2.2
    · exact ih hc.2.2 y hy

theorem capped_zero (l : Nat) : Capped 0 0 (List.replicate l 0) := by
  induction l with
  | zero => exact ⟨le_rfl, le_rfl⟩
  | succ l ih => exact ⟨le_rfl, by simp, ih⟩

theorem erase_none_of_strict_cap {m v : Int} {xs : List Int} (hc : Capped (m - 1) v xs) :
    erasePair m v xs = none := by
  induction xs generalizing v with
  | nil => rfl
  | cons x xs ih =>
    have ht : tight m x xs = false := by
      apply tight_false_of_lt
      have := (capped_head hc.2.2).2
      omega
    simp only [erasePair, ht, Bool.false_eq_true, ite_false, ih hc.2.2, Option.map_none]

theorem vacancy_change (a k m : Nat) (hm : m ≤ k) :
    vacancy (a + 2) k m = vacancy a (k - m) m := by
  simp only [vacancy, Nat.cast_add, Nat.cast_ofNat, Int.ofNat_sub hm]
  ring

theorem code_sum {l k : Nat} {cs : Code} (hv : codeValid l k cs) :
    (cs.map Prod.fst).sum = k := by
  induction cs generalizing l k with
  | nil => rw [codeValid.eq_def] at hv; exact hv.symm
  | cons pair cs ih =>
    obtain ⟨m, r⟩ := pair
    rw [codeValid.eq_def] at hv
    obtain ⟨_, hm, _, _, h⟩ := hv
    cases l with
    | zero => exact False.elim h
    | succ l =>
      cases l with
      | zero =>
        obtain ⟨rfl, rfl, rfl⟩ := h
        simp
      | succ l =>
        have hs := ih h.1
        simp only [List.map_cons, List.sum_cons, hs]
        omega

theorem limit_virtual (m : Nat) : limit m 0 [m] = 0 := by
  simp [limit, tight]

theorem realize_spec {l k : Nat} {cs : Code} (hv : codeValid l k cs) :
    let xs := realize l cs
    xs ∈ histograms l k ∧ rank xs = codeRank cs ∧
    match cs with
    | [] => Capped 0 0 xs
    | (m,r) :: rest =>
      Capped m 0 xs ∧ limit m 0 xs = r ∧
        (∀ a : Nat, Capped a 0 xs → m ≤ a) ∧
        (∀ j : Nat, l = j + 2 → erasePair m 0 xs = some (realize j rest, r)) := by
  induction cs generalizing l k with
  | nil =>
    rw [codeValid.eq_def] at hv
    subst k
    exact ⟨by rw [histogramZero]; exact Finset.mem_singleton_self _,
      rank_replicate_zero l, capped_zero l⟩
  | cons p cs ih =>
    obtain ⟨m,r⟩ := p
    rw [codeValid.eq_def] at hv
    obtain ⟨hp, hm, hr, hb, h⟩ := hv
    cases l with
    | zero => exact False.elim h
    | succ l =>
      cases l with
      | zero =>
        obtain ⟨rfl, rfl, rfl⟩ := h
        change [↑m] ∈ histograms 1 m ∧ rank [↑m] = codeRank [(m, 0)] ∧
          Capped m 0 [↑m] ∧ limit m 0 [↑m] = 0 ∧
          (∀ a : Nat, Capped a 0 [↑m] → m ≤ a) ∧
          (∀ j : Nat, 1 = j + 2 → _)
        refine ⟨by rw [histogramOne]; exact Finset.mem_singleton_self _,
          by simp [rank, codeRank], ?_, limit_virtual m, ?_, by omega⟩
        · exact ⟨le_rfl, by simp, Int.natCast_nonneg _, le_rfl⟩
        · intro a ha
          exact_mod_cast ha.2.2.2
      | succ l =>
        obtain ⟨hvPrev, hNext⟩ := h
        obtain ⟨hg, hRank, hRest⟩ := ih hvPrev
        let xs := realize l cs
        have hLn : xs.length = l := (mem_histograms.mp hg).1
        have hSum : xs.sum = ((k - m : Nat) : Int) := (mem_histograms.mp hg).2.1
        have hVacancy : r ≤ vacancy l (k - m) m := (vacancy_change l k m hm) ▸ hb
        have prior : Capped m 0 xs ∧ r ≤ limit m 0 xs := by
          cases cs with
          | nil =>
            have hstrict : Capped (↑m - 1) 0 xs := capped_mono (by omega) hRest
            have hEmpty := erase_none_of_strict_cap hstrict
            have hLim := erase_none_limit hEmpty
            refine ⟨capped_mono (by omega) hRest, ?_⟩
            simpa only [hLim, hLn, hSum, vacancy, sub_zero] using hVacancy
          | cons p rs =>
            obtain ⟨m', r'⟩ := p
            obtain ⟨hc', hLim', _, _⟩ := hRest
            obtain ⟨hb', hn'⟩ := hNext
            refine ⟨capped_mono (by omega) hc', ?_⟩
            by_cases he : m' = m
            · subst m'
              rw [hLim']
              exact hn' rfl
            · have hstrict : Capped (↑m - 1) 0 xs := capped_mono (by omega) hc'
              have hLim := erase_none_limit (erase_none_of_strict_cap hstrict)
              simpa only [hLim, hLn, hSum, vacancy, sub_zero] using hVacancy
        obtain ⟨hc, he, hlen, hsum, hrank, _⟩ := insert_properties prior.1 hr prior.2
        have ⟨_, _, hLimit, _, _, _⟩ := erase_properties hc he
        change insertPair m 0 r xs ∈ histograms (l + 1 + 1) k ∧
          rank (insertPair m 0 r xs) = codeRank ((m, r) :: cs) ∧
          Capped m 0 (insertPair m 0 r xs) ∧ limit m 0 (insertPair m 0 r xs) = r ∧
            (∀ a : Nat, Capped a 0 (insertPair m 0 r xs) → m ≤ a) ∧
            (∀ j : Nat, l + 1 + 1 = j + 2 →
              erasePair m 0 (insertPair m 0 r xs) = some (realize j cs, r))
        refine ⟨mem_histograms.mpr ⟨by rw [hlen, hLn], ?_, capped_nonneg hc⟩,
          ?_, hc, hLimit, ?_, ?_⟩
        · rw [hsum, hSum, Int.ofNat_sub hm]
          omega
        · rw [hrank, hRank, hSum]
          simp [codeRank, code_sum hvPrev]
        · intro a ha
          by_contra hma
          have hh : Capped (↑m - 1) 0 (insertPair m 0 r xs) := capped_mono (by omega) ha
          have hn := erase_none_of_strict_cap hh
          rw [he] at hn
          contradiction
        · intro j hj
          have hjl : j = l := by omega
          subst j
          exact he


theorem limit_le_vacancy {m v : Int} {xs : List Int} (hc : Capped m v xs) :
    limit m v xs ≤ m * ((xs.length : Int) + 1) - 2 * xs.sum - v := by
  induction xs generalizing v with
  | nil => simp [limit]
  | cons x xs ih =>
    have h := ih hc.2.2
    have hn := limit_nonneg hc.2.2
    rw [limit]
    have he : m * (((x :: xs).length : Int) + 1) - 2 * (x :: xs).sum - v =
      m - v - x + (m * ((xs.length : Int) + 1) - 2 * xs.sum - x) := by
      simp only [List.length_cons, List.sum_cons, Nat.cast_add, Nat.cast_one]
      ring
    rw [he]
    split <;> omega

theorem capped_of_sum {v : Int} {xs : List Int} (hv : 0 ≤ v) (hx : ∀ x ∈ xs, 0 ≤ x) :
    Capped (v + xs.sum) v xs := by
  induction xs generalizing v with
  | nil => simpa [Capped] using hv
  | cons x xs ih =>
    have hxt : ∀ y ∈ xs, 0 ≤ y := fun y hy => hx _ (List.mem_cons_of_mem _ hy)
    have hxn := hx _ (List.mem_cons_self ..)
    have hs := List.sum_nonneg hxt
    refine ⟨hv, ?_, capped_mono ?_ (ih hxn hxt)⟩ <;> simp only [List.sum_cons] <;> omega

theorem capped_zero_sum {v : Int} {xs : List Int} (hc : Capped 0 v xs) : xs.sum = 0 := by
  induction xs generalizing v with
  | nil => rfl
  | cons x xs ih =>
    have h1 := hc.1
    have h2 := hc.2.1
    have h3 := capped_prev hc.2.2
    have h4 := ih hc.2.2
    simp only [List.sum_cons, h4]
    omega

theorem code_surj {l k : Nat} {xs : List Int} (hx : xs ∈ histograms l k) :
    ∃ cs : Code, codeValid l k cs ∧ realize l cs = xs := by
  induction l using Nat.strong_induction_on generalizing k xs with
  | ind l ih =>
    by_cases hk : k = 0
    · subst k
      rw [histogramZero, Finset.mem_singleton] at hx
      exact ⟨[], by simp [codeValid], by simpa [realize] using hx.symm⟩
    obtain ⟨hLen, hSum, hPos⟩ := mem_histograms.mp hx
    cases l with
    | zero =>
      have he := List.length_eq_zero_iff.mp hLen
      simp [he] at hSum
      omega
    | succ a =>
      cases a with
      | zero =>
        rw [histogramOne, Finset.mem_singleton] at hx
        refine ⟨[(k, 0)], ?_, ?_⟩
        · rw [codeValid.eq_def]
          have hk1 : 0 < k := by omega
          simp only [vacancy, hk1, true_and, le_refl, and_true]
          norm_num
          omega
        · simpa [realize] using hx.symm
      | succ a =>
        classical
        have hck : Capped k 0 xs := by simpa [hSum] using capped_of_sum (v := 0) le_rfl hPos
        let existsCap : ∃ m : Nat, Capped m 0 xs := ⟨k, hck⟩
        let m := Nat.find existsCap
        have hc : Capped m 0 xs := Nat.find_spec existsCap
        have hmk : m ≤ k := Nat.find_min' existsCap hck
        have hm : 0 < m := by
          by_contra hz
          have hzero : m = 0 := by omega
          rw [hzero, Nat.cast_zero] at hc
          have hh := capped_zero_sum hc
          omega
        have hCast : ((m - 1 : Nat) : Int) = (m : Int) - 1 := by
          rw [Int.ofNat_sub (by omega)]
          rfl
        cases he : erasePair m 0 xs with
        | none =>
          have hl : 2 ≤ xs.length := by omega
          have hlower := erase_none_cap hl hc he
          have hM := Nat.find_min' existsCap (m := m - 1) (by simpa [hCast] using hlower)
          change m ≤ m - 1 at hM
          omega
        | some p =>
          obtain ⟨ys, r⟩ := p
          obtain ⟨hcy, hr, hR, hrY, hI, _⟩ := erase_properties hc he
          obtain ⟨_, _, hLen', hSum', _, _⟩ := insert_properties hcy hr hrY
          rw [hI, hLen] at hLen'
          rw [hI, hSum] at hSum'
          have hMem : ys ∈ histograms a (k - m) :=
            mem_histograms.mpr ⟨by omega, by rw [Int.ofNat_sub hmk]; omega, capped_nonneg hcy⟩
          obtain ⟨cs, hv, hEq⟩ := ih a (by omega) hMem
          have hNext : nextValid m r cs := by
            cases cs with
            | nil => trivial
            | cons p rs =>
              obtain ⟨m',r'⟩ := p
              obtain ⟨_, _, _, hLim, hMin, _⟩ := realize_spec hv
              refine ⟨hMin _ (hEq.symm ▸ hcy), ?_⟩
              intro h
              subst m'
              rw [hEq] at hLim
              omega
          refine ⟨(m,r) :: cs, ?_, ?_⟩
          · rw [codeValid.eq_def]
            refine ⟨hm, hmk, hr, ?_, hv, hNext⟩
            have hW := limit_le_vacancy hc
            rw [hR, hLen, hSum, sub_zero] at hW
            exact hW
          · rw [realize, hEq, hI]

theorem code_inj {l k : Nat} {cs ds : Code}
    (hc : codeValid l k cs) (hd : codeValid l k ds)
    (he : realize l cs = realize l ds) : cs = ds := by
  induction l using Nat.strong_induction_on generalizing k cs ds with
  | ind l ih =>
    cases cs with
    | nil =>
      cases ds with
      | nil => rfl
      | cons p ds =>
        obtain ⟨m,r⟩ := p
        rw [codeValid.eq_def] at hc hd
        have hm := hd.1
        have hmk := hd.2.1
        omega
    | cons p cs =>
      obtain ⟨m,r⟩ := p
      cases ds with
      | nil =>
        rw [codeValid.eq_def] at hc hd
        have hm := hc.1
        have hmk := hc.2.1
        omega
      | cons p ds =>
        obtain ⟨m',r'⟩ := p
        obtain ⟨_, _, hCc, _, hCm, hCe⟩ := realize_spec hc
        obtain ⟨_, _, hDc, _, hDm, hDe⟩ := realize_spec hd
        have hM : m = m' := le_antisymm (hCm _ (he.symm ▸ hDc)) (hDm _ (he ▸ hCc))
        subst m'
        rw [codeValid.eq_def] at hc hd
        obtain ⟨_, _, _, _, hc⟩ := hc
        obtain ⟨_, _, _, _, hd⟩ := hd
        cases l with
        | zero => exact False.elim hc
        | succ a =>
          cases a with
          | zero =>
            obtain ⟨rfl, _, rfl⟩ := hc
            obtain ⟨rfl, _, rfl⟩ := hd
            rfl
          | succ a =>
            have hx := hCe a rfl
            rw [he, hDe a rfl] at hx
            obtain ⟨hl, hr⟩ := Prod.mk.inj (Option.some.inj hx)
            subst r'
            exact congrArg ((m,r) :: ·) (ih a (by omega) hd.1 hc.1 hl).symm

end KohGapProof

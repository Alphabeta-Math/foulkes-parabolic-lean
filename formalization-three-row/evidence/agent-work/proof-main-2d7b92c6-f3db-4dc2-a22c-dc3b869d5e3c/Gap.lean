import FoulkesThreeRow.GaussianRectangleEnumeration

namespace KohGapProof

-- Zeilberger, "Kathy O'Hara's Constructive Proof of the Unimodality of
-- the Gaussian Polynomials", §7(ii), (i), (iv), (iii), (v)–(vii).
-- https://sites.math.rutgers.edu/~zeilberg/mamarim/mamarimTeX/ohara.tex
-- The bijection and its rank change suffice for the polynomial identity.
-- Step (viii) concerns order preservation and is unnecessary here.
-- Work in the reversed list of successive differences, including the
-- two sentinels. The rightmost maximizing pair is the first adjacent
-- pair summing to m. With preceding gap v, a cut before x has coordinate
-- interval of length m-v-x. At a tight pair this scan stops.
-- In the argument after (10.a), the source has p_a ≤ b−m. For a=b=2
-- and p=(1,2), the spread m is 2 and p_a=2>b−m. The spread constraint
-- b−p_(a−1)≤m gives p_a≥b−m. The local bound below follows directly
-- by summing nonnegative gap slacks.
def Capped (m v : Int) : List Int → Prop
  | [] => 0 ≤ v ∧ v ≤ m
  | x :: xs => 0 ≤ v ∧ v + x ≤ m ∧ Capped m x xs

def tight (m x : Int) : List Int → Bool
  | [] => false
  | y :: _ => decide (x + y = m)

def limit (m v : Int) : List Int → Int
  | [] => m - v
  | x :: xs => m - v - x + if tight m x xs then 0 else limit m x xs

def insertPair (m v r : Int) : List Int → List Int
  | [] => [m - v - r, v + r]
  | x :: xs =>
    if r ≤ m - v - x then (m - v - r) :: (v + r) :: x :: xs
    else x :: insertPair m x (r - (m - v - x)) xs

def erasePair (m v : Int) : List Int → Option (List Int × Int)
  | [] => none
  | x :: xs =>
    if tight m x xs then some (xs.tail, xs.headD 0 - v)
    else (erasePair m x xs).map fun (ys, r) => (x :: ys, m - v - x + r)

def rank : List Int → Int
  | [] => 0
  | _ :: xs => xs.sum + rank xs

theorem capped_prev {m v : Int} {xs : List Int} (h : Capped m v xs) :
    0 ≤ v := by
  cases xs <;> exact h.1

theorem capped_head {m v : Int} {xs : List Int} (h : Capped m v xs) :
    0 ≤ xs.headD 0 ∧ v + xs.headD 0 ≤ m := by
  cases xs with
  | nil => simpa [Capped] using h.2
  | cons x xs => exact ⟨capped_prev h.2.2, h.2.1⟩

theorem capped_mono {m m' v : Int} (hmm : m ≤ m') {xs : List Int} :
    Capped m v xs → Capped m' v xs := by
  induction xs generalizing v with
  | nil => exact fun h => ⟨h.1, h.2.trans hmm⟩
  | cons x xs ih => exact fun h => ⟨h.1, h.2.1.trans hmm, ih h.2.2⟩

theorem limit_nonneg {m v : Int} {xs : List Int} (h : Capped m v xs) :
    0 ≤ limit m v xs := by
  induction xs generalizing v with
  | nil =>
    have hv := h.2
    simp only [limit]
    omega
  | cons x xs ih =>
    have hv := h.2.1
    have hi := ih h.2.2
    simp only [limit]
    split <;> omega

theorem limit_ge_slack {m v : Int} {xs : List Int} (h : Capped m v xs) :
    m - v - xs.headD 0 ≤ limit m v xs := by
  cases xs with
  | nil => simp [limit]
  | cons x xs =>
    have hi := limit_nonneg h.2.2
    simp only [limit, List.headD_cons]
    split <;> omega

theorem tight_false_of_lt {m x : Int} {xs : List Int} (h : x + xs.headD 0 < m) :
    tight m x xs = false := by
  cases xs with
  | nil => rfl
  | cons y ys => simp only [tight, decide_eq_false_iff_not]; exact ne_of_lt h

theorem insert_properties {m v r : Int} {xs : List Int} (hc : Capped m v xs)
    (hr : 0 ≤ r) (hb : r ≤ limit m v xs) :
    let ys := insertPair m v r xs
    Capped m v ys ∧ erasePair m v ys = some (xs, r) ∧
    ys.length = xs.length + 2 ∧ ys.sum = xs.sum + m ∧
    rank ys = rank xs + 2 * xs.sum + v + r ∧
    (0 < r → v + xs.headD 0 < m → v + ys.headD 0 < m) := by
  induction xs generalizing v r with
  | nil =>
    have hv : 0 ≤ v := hc.1
    have hs : r ≤ m - v := hb
    dsimp only [insertPair]
    have hsum : m - v - r + (v + r) = m := by omega
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [Capped]
      omega
    · simp [erasePair, tight, hsum]
    · rfl
    · simp [hsum]
    · simp [rank]
    · simp
      omega
  | cons x xs ih =>
    let s := m - v - x
    have hs : 0 ≤ s := by have := hc.2.1; dsimp [s]; omega
    have hv : 0 ≤ v := hc.1
    have hx := capped_prev hc.2.2
    have hsum : m - v - r + (v + r) = m := by omega
    change
      let ys := if r ≤ s then (m - v - r) :: (v + r) :: x :: xs
        else x :: insertPair m x (r - s) xs
      Capped m v ys ∧ erasePair m v ys = some (x :: xs, r) ∧
      ys.length = (x :: xs).length + 2 ∧ ys.sum = (x :: xs).sum + m ∧
      rank ys = rank (x :: xs) + 2 * (x :: xs).sum + v + r ∧
      (0 < r → v + x < m → v + ys.headD 0 < m)
    dsimp only
    by_cases hcut : r ≤ s
    · rw [ite_eq_left hcut]
      refine ⟨?_, ?_, rfl, ?_, ?_, ?_⟩
      · simp only [Capped]
        refine ⟨hv, ?_, ?_, ?_, ?_, ?_, hc.2.2⟩ <;> dsimp [s] at hcut <;> omega
      · simp [erasePair, tight, hsum]
      · simp only [List.sum_cons]
        omega
      · simp only [rank, List.sum_cons]
        omega
      · simp only [List.headD_cons]
        omega
    · rw [ite_eq_right hcut]
      have hpos : 0 < r - s := by omega
      have ht : tight m x xs = false := by
        cases h : tight m x xs
        · rfl
        · simp only [limit, h, ite_true, add_zero] at hb
          change r ≤ s at hb
          contradiction
      have hnext : r - s ≤ limit m x xs := by
        simp only [limit, ht, Bool.false_eq_true, ite_false] at hb
        change r ≤ s + limit m x xs at hb
        omega
      have hxlt : x + xs.headD 0 < m := by
        cases xs with
        | nil =>
          simp only [limit] at hnext
          simp only [List.headD_nil]
          omega
        | cons y ys =>
          have hh := hc.2.2.2.1
          have hne : x + y ≠ m := by simpa [tight] using ht
          simp only [List.headD_cons]
          omega
      obtain ⟨hi, he, hn, hsu, hR, hlt⟩ := ih hc.2.2 (le_of_lt hpos) hnext
      have ht' := tight_false_of_lt (hlt hpos hxlt)
      refine ⟨⟨hv, hc.2.1, hi⟩, ?_, ?_, ?_, ?_, ?_⟩
      · rw [erasePair, ite_eq_right (by simpa using ht'), he]
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, true_and]
        change s + (r - s) = r
        omega
      · simp only [List.length_cons, hn]
      · simp only [List.sum_cons, hsu]
        omega
      · simp only [rank, hR, hsu, List.sum_cons]
        dsimp [s]
        omega
      · simp only [List.headD_cons]
        exact fun _ h => h

theorem capped_change_prev {m v w : Int} {xs : List Int}
    (hw : 0 ≤ w) (hwv : w ≤ v) (hc : Capped m v xs) :
    Capped m w xs := by
  cases xs with
  | nil => exact ⟨hw, hwv.trans hc.2⟩
  | cons x xs => exact ⟨hw, by have := hc.2.1; omega, hc.2.2⟩

theorem erase_properties {m v r : Int} {xs ys : List Int}
    (hc : Capped m v xs) (he : erasePair m v xs = some (ys, r)) :
    Capped m v ys ∧ 0 ≤ r ∧ limit m v xs = r ∧ r ≤ limit m v ys ∧
    insertPair m v r ys = xs ∧
    (0 < r → v + xs.headD 0 < m → v + ys.headD 0 < m) := by
  induction xs generalizing v r ys with
  | nil => simp [erasePair] at he
  | cons x xs ih =>
    cases xs with
    | nil => simp [erasePair, tight] at he
    | cons z zs =>
      by_cases ht : x + z = m
      · simp only [erasePair, tight, ht, decide_true, ite_true, List.tail_cons,
          List.headD_cons, Option.some.injEq, Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        have hv := hc.1
        have hc' := hc.2.1
        have hz := capped_head hc.2.2.2.2
        have hle : v ≤ z := by omega
        have hy := capped_change_prev hv hle hc.2.2.2.2
        have hslack : z - v ≤ m - v - zs.headD 0 := by omega
        have hsum : m - v - (z - v) = x := by omega
        have hcoord : v + (z - v) = z := by omega
        refine ⟨hy, by omega, ?_, hslack.trans (limit_ge_slack hy), ?_, ?_⟩
        · simp only [limit, tight, ht, decide_true, ite_true]
          omega
        · cases zs with
          | nil => simp only [insertPair, hsum, hcoord]
          | cons y zs =>
            simp only [List.headD_cons] at hslack
            rw [insertPair, ite_eq_left hslack, hsum, hcoord]
        · intro hr _
          omega
      · have ht' : tight m x (z :: zs) = false := by simp [tight, ht]
        rw [erasePair, ite_eq_right (by simp [ht'])] at he
        cases hEx : erasePair m x (z :: zs) with
        | none => simp [hEx] at he
        | some p =>
          obtain ⟨rest, coord⟩ := p
          simp only [hEx, Option.map_some, Option.some.injEq, Prod.mk.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          obtain ⟨hy, hn, hold, hnew, hins, hstrict⟩ := ih hc.2.2 hEx
          have hlt : x + z < m := by have := hc.2.2.2.1; omega
          have hpos : 0 < coord := by
            have hlo := limit_ge_slack hc.2.2
            simp only [List.headD_cons] at hlo
            omega
          have hylt := hstrict hpos hlt
          have hbound := hc.2.1
          have hcut : ¬m - v - x + coord ≤ m - v - x := by omega
          have hadd : m - v - x + coord - (m - v - x) = coord := by omega
          refine ⟨⟨hc.1, hbound, hy⟩, by omega, ?_, ?_, ?_, ?_⟩
          · rw [limit, ite_eq_right (by simp [ht']), hold]
          · simp only [limit, tight_false_of_lt hylt, Bool.false_eq_true, ite_false]
            omega
          · rw [insertPair, ite_eq_right hcut, hadd, hins]
          · simp only [List.headD_cons]
            exact fun _ h => h

theorem erase_none_limit {m v : Int} {xs : List Int}
    (he : erasePair m v xs = none) :
    limit m v xs = m * ((xs.length : Int) + 1) - 2 * xs.sum - v := by
  induction xs generalizing v with
  | nil => simp [limit]
  | cons x xs ih =>
    cases ht : tight m x xs
    · simp only [erasePair, ht, Bool.false_eq_true, ite_false, Option.map_eq_none_iff] at he
      simp only [limit, ht, Bool.false_eq_true, ite_false, ih he, List.length_cons,
        Nat.cast_add, Nat.cast_one, List.sum_cons]
      ring
    · simp [erasePair, ht] at he

theorem erase_none_cap {m : Int} {xs : List Int}
    (hlen : 2 ≤ xs.length) (hc : Capped m 0 xs) (he : erasePair m 0 xs = none) :
    Capped (m - 1) 0 xs := by
  have descend (v : Int) (l : List Int) (hv : v + l.headD 0 < m)
      (hc : Capped m v l) (he : erasePair m v l = none) :
      Capped (m - 1) v l := by
    induction l generalizing v with
    | nil =>
      simp only [List.headD_nil, add_zero] at hv
      exact ⟨hc.1, by omega⟩
    | cons x l ih =>
      have hxt : x + l.headD 0 < m := by
        cases l with
        | nil =>
          simp only [List.headD_nil, add_zero]
          simp only [List.headD_cons] at hv
          have := hc.1
          omega
        | cons y l =>
          have hb := hc.2.2.2.1
          have hn : x + y ≠ m := by
            intro h
            simp [erasePair, tight, h] at he
          simp only [List.headD_cons]
          omega
      have hel : erasePair m x l = none := by
        simpa only [erasePair, tight_false_of_lt hxt, Bool.false_eq_true, ite_false,
          Option.map_eq_none_iff] using he
      have hvl : v + x ≤ m - 1 := by
        simp only [List.headD_cons] at hv
        omega
      exact ⟨hc.1, hvl, ih x hxt hc.2.2 hel⟩
  apply descend 0 xs _ hc he
  rcases xs with _ | ⟨x, _ | ⟨y, zs⟩⟩
  · simp at hlen
  · simp at hlen
  have hn : x + y ≠ m := by
    intro h
    simp [erasePair, tight, h] at he
  have hx := hc.2.2.2.1
  have hy := capped_prev hc.2.2.2.2
  simp only [List.headD_cons, zero_add]
  omega

end KohGapProof

#print axioms KohGapProof.insert_properties
#print axioms KohGapProof.erase_properties
#print axioms KohGapProof.erase_none_limit
#print axioms KohGapProof.erase_none_cap

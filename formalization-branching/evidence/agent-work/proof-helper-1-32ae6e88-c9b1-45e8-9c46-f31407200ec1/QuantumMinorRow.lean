import CapelliEvaluationBase
import Mathlib.GroupTheory.Perm.Sign

namespace MolevCapelliEvaluationSupport

attribute [local instance 100] LieRing.ofAssociativeRing

open scoped BigOperators

section
variable {n : Nat} {V : Type*} [AddCommGroup V] [Module Complex V]

private theorem minor_root_bracket (D : MatrixAction n V) (a b i j : Fin (n + 2)) :
    root D a b * root D i j - root D i j * root D a b =
      (if b = i then root D a j else 0) - (if j = a then root D i b else 0) := by
  have h := D.map_lie (Matrix.single a b 1) (Matrix.single i j 1)
  change D _ = root D a b * root D i j - root D i j * root D a b at h
  have hb := Matrix.lie_single_single a b i j (1 : Complex) (1 : Complex)
  simp only [mul_one] at hb
  rw [← h, hb, map_sub]
  split <;> split <;> simp_all [root]

private theorem minor_shifted_bracket (D : MatrixAction n V) (a b c d : Fin (n + 2))
    (s t : Complex) :
    entry D a b s * entry D c d t - entry D c d t * entry D a b s =
      (if b = c then root D a d else 0) - (if d = a then root D c b else 0) := by
  rw [← minor_root_bracket D a b c d]
  unfold entry
  simp only [add_mul, mul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
    one_mul, mul_one, smul_add, smul_smul]
  rw [mul_comm (if c = d then t else 0) (if a = b then s else 0)]
  abel

private theorem minor_entry_sub_one (D : MatrixAction n V) (a b : Fin (n + 2)) (t : Complex) :
    entry D a b (t - 1) = entry D a b t - (if a = b then (1 : Complex) else 0) • 1 := by
  unfold entry
  split
  · simp_all [sub_smul]
    abel
  · simp

private theorem minor_split_adjacent_prod {A : Type*} [Monoid A] {p q : Nat}
    (f : Fin (p + 2 + q) → A) :
    (List.ofFn f).prod =
      (List.ofFn fun j : Fin p => f ⟨j.val, by have := j.isLt; omega⟩).prod *
      (f ⟨p, by omega⟩ * f ⟨p + 1, by omega⟩) *
      (List.ofFn fun j : Fin q => f ⟨p + 2 + j.val, by have := j.isLt; omega⟩).prod := by
  rw [List.ofFn_add (n := p + 2) (m := q), List.prod_append,
    List.ofFn_add (n := p) (m := 2), List.prod_append]
  simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one]
  rfl

private theorem reversed_interchange (D : MatrixAction n V) (a b c d : Fin (n + 2))
    (t : Complex) :
    entry D a b (t - 1) * entry D c d t - entry D c d (t - 1) * entry D a b t =
      ((if b = c then root D a d else 0) - (if d = a then root D c b else 0)) -
        (if a = b then root D c d else 0) + (if c = d then root D a b else 0) := by
  rw [minor_entry_sub_one, minor_entry_sub_one]
  calc
    _ = (entry D a b t * entry D c d t - entry D c d t * entry D a b t) -
        (if a = b then (1 : Complex) else 0) • entry D c d t +
        (if c = d then (1 : Complex) else 0) • entry D a b t := by
          simp only [sub_mul, Algebra.smul_mul_assoc, one_mul]
          abel
    _ = _ := by
      rw [minor_shifted_bracket]
      by_cases hab : a = b <;> by_cases hcd : c = d <;> simp [entry, hab, hcd]
      abel

private theorem adjacent_rows (D : MatrixAction n V) (a b r s : Fin (n + 2)) (t : Complex) :
    entry D b s (t - 1) * entry D a r t - entry D b r (t - 1) * entry D a s t =
      -(entry D a s (t - 1) * entry D b r t - entry D a r (t - 1) * entry D b s t) := by
  calc
    _ = (entry D b s (t - 1) * entry D a r t - entry D a r (t - 1) * entry D b s t) +
        (entry D a s (t - 1) * entry D b r t - entry D b r (t - 1) * entry D a s t) -
        (entry D a s (t - 1) * entry D b r t - entry D a r (t - 1) * entry D b s t) := by abel
    _ = _ := by
      rw [reversed_interchange, reversed_interchange]
      simp only [eq_comm (a := s) (b := a), eq_comm (a := r) (b := b),
        eq_comm (a := s) (b := b), eq_comm (a := r) (b := a)]
      abel

private theorem minor_signC_mul {k : Nat} (σ τ : Equiv.Perm (Fin k)) :
    signC (σ * τ) = signC σ * signC τ := by simp [signC]

private theorem minor_signC_swap {k : Nat} {p q : Fin k} (h : p ≠ q) :
    signC (Equiv.swap p q) = -1 := by simp [signC, Equiv.Perm.sign_swap h]

private theorem signC_mul_self {k : Nat} (σ : Equiv.Perm (Fin k)) :
    signC σ * signC σ = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [signC, h]

/-- An adjacent transposition fixes both outside ranges of the word. -/
private theorem adjacent_fix {p q : Nat} (j : Fin (p + 2 + q))
    (h : j.val < p ∨ p + 1 < j.val) :
    Equiv.swap (⟨p, by omega⟩ : Fin (p + 2 + q)) ⟨p + 1, by omega⟩ j = j := by
  apply Equiv.swap_apply_of_ne_of_ne
  · intro e
    have := congrArg Fin.val e
    change j.val = p at this
    omega
  · intro e
    have := congrArg Fin.val e
    change j.val = p + 1 at this
    omega

private theorem split_reversed_prod {A : Type*} [Monoid A] {p q : Nat}
    (f : Fin (p + 2 + q) → A) :
    (List.ofFn f).reverse.prod =
      (List.ofFn fun j : Fin q => f ⟨p + 2 + j.val, by have := j.isLt; omega⟩).reverse.prod *
      (f ⟨p + 1, by omega⟩ * f ⟨p, by omega⟩) *
      (List.ofFn fun j : Fin p => f ⟨j.val, by have := j.isLt; omega⟩).reverse.prod := by
  rw [List.ofFn_add (n := p + 2) (m := q), List.reverse_append, List.prod_append,
    List.ofFn_add (n := p) (m := 2), List.reverse_append, List.prod_append]
  simp only [List.ofFn_succ, List.ofFn_zero, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.prod_append, List.prod_cons, List.prod_nil, mul_one, mul_assoc]
  rfl

private theorem paired_reversed (D : MatrixAction n V) {p q : Nat}
    (R C : Fin (p + 2 + q) → Fin (n + 2)) (u : Complex)
    (σ : Equiv.Perm (Fin (p + 2 + q))) :
    let a : Fin (p + 2 + q) := ⟨p, by omega⟩
    let b : Fin (p + 2 + q) := ⟨p + 1, by omega⟩
    let τ := Equiv.swap a b
    let W := fun (R : Fin (p + 2 + q) → Fin (n + 2)) (κ : Equiv.Perm (Fin (p + 2 + q))) =>
      (List.ofFn (fun j : Fin (p + 2 + q) =>
        entry D (R j) (C (κ j)) (u - (j.val : Complex)))).reverse.prod
    W R σ - W R (σ * τ) = -(W (R ∘ τ) σ - W (R ∘ τ) (σ * τ)) := by
  intro a b τ W
  have hpre (j : Fin p) : τ ⟨j.val, by have := j.isLt; omega⟩ =
      ⟨j.val, by have := j.isLt; omega⟩ :=
    adjacent_fix _ (Or.inl j.isLt)
  have hpost (j : Fin q) : τ ⟨p + 2 + j.val, by have := j.isLt; omega⟩ =
      ⟨p + 2 + j.val, by have := j.isLt; omega⟩ :=
    adjacent_fix _ (Or.inr (by change p + 1 < p + 2 + j.val; omega))
  have ha : τ (⟨p, by omega⟩ : Fin (p + 2 + q)) = ⟨p + 1, by omega⟩ :=
    Equiv.swap_apply_left _ _
  have hb : τ (⟨p + 1, by omega⟩ : Fin (p + 2 + q)) = ⟨p, by omega⟩ :=
    Equiv.swap_apply_right _ _
  have ht : u - ((p + 1 : Nat) : Complex) = u - (p : Complex) - 1 := by
    push_cast
    ring
  change W R σ - W R (σ * τ) = -(W (R ∘ τ) σ - W (R ∘ τ) (σ * τ))
  dsimp only [W]
  simp only [split_reversed_prod, Equiv.Perm.mul_apply, Function.comp_apply,
    hpre, hpost, ha, hb]
  rw [ht]
  simp only [← sub_mul, ← mul_sub]
  rw [adjacent_rows, mul_neg, neg_mul]

private theorem rowMinor_adjacent_swap (D : MatrixAction n V) {p q : Nat}
    (R C : Fin (p + 2 + q) → Fin (n + 2)) (u : Complex) :
    let a : Fin (p + 2 + q) := ⟨p, by omega⟩
    let b : Fin (p + 2 + q) := ⟨p + 1, by omega⟩
    rowMinor D R C u = -rowMinor D (R ∘ Equiv.swap a b) C u := by
  classical
  intro a b
  let τ := Equiv.swap a b
  let W := fun (R : Fin (p + 2 + q) → Fin (n + 2)) (κ : Equiv.Perm (Fin (p + 2 + q))) =>
    (List.ofFn (fun j : Fin (p + 2 + q) =>
      entry D (R j) (C (κ j)) (u - (j.val : Complex)))).reverse.prod
  let F := fun R σ => signC σ • W R σ
  have hab : a ≠ b := by
    intro h
    have h' := congrArg Fin.val h
    change p = p + 1 at h'
    omega
  have hterm (σ : Equiv.Perm (Fin (p + 2 + q))) :
      F R σ + F R (σ * τ) = -(F (R ∘ τ) σ + F (R ∘ τ) (σ * τ)) := by
    dsimp only [F]
    rw [minor_signC_mul, show signC τ = -1 from minor_signC_swap hab, mul_neg, mul_one,
      neg_smul, neg_smul, ← sub_eq_add_neg, ← sub_eq_add_neg,
      ← smul_sub, ← smul_sub, ← smul_neg]
    exact congrArg (fun T : Module.End Complex V => signC σ • T) (paired_reversed D R C u σ)
  have hsum (R' : Fin (p + 2 + q) → Fin (n + 2)) :
      (∑ σ : Equiv.Perm (Fin (p + 2 + q)), F R' (σ * τ)) =
      ∑ σ : Equiv.Perm (Fin (p + 2 + q)), F R' σ :=
    Equiv.sum_comp (Equiv.mulRight τ) (F R')
  have htotal :
      (∑ σ : Equiv.Perm (Fin (p + 2 + q)), (F R σ + F R (σ * τ))) =
      ∑ σ : Equiv.Perm (Fin (p + 2 + q)), -(F (R ∘ τ) σ + F (R ∘ τ) (σ * τ)) :=
    Finset.sum_congr rfl fun σ _ => hterm σ
  rw [Finset.sum_neg_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, hsum, hsum] at htotal
  change (∑ σ, F R σ) = -(∑ σ, F (R ∘ τ) σ)
  apply (smul_right_injective (Module.End Complex V) (show (2 : Complex) ≠ 0 by norm_num))
  simpa only [two_smul, neg_add_rev] using htotal

private theorem perm_of_adjacent {k : Nat} (P : Equiv.Perm (Fin k) → Prop)
    (hone : P 1) (hmul : ∀ σ τ, P σ → P τ → P (σ * τ))
    (hadj : ∀ (p : Nat) (hp : p + 1 < k), P (Equiv.swap ⟨p, by omega⟩ ⟨p + 1, hp⟩))
    (σ : Equiv.Perm (Fin k)) : P σ := by
  cases k with
  | zero =>
    have h : σ = 1 := Equiv.ext fun j => Fin.elim0 j
    simpa [h] using hone
  | succ k =>
    have hm : σ ∈ Submonoid.closure (Set.range fun i : Fin k => Equiv.swap i.castSucc i.succ) := by
      rw [Equiv.Perm.mclosure_swap_castSucc_succ]
      exact Submonoid.mem_top _
    induction hm using Submonoid.closure_induction with
    | mem σ h =>
      obtain ⟨i, rfl⟩ := h
      exact hadj i.val (by have := i.isLt; omega)
    | one => exact hone
    | mul x y _ _ hx hy => exact hmul x y hx hy

private theorem alternating_of_adjacent {k : Nat} {X E : Type*}
    [AddCommGroup E] [Module Complex E] (T : (Fin k → X) → E)
    (hadj : ∀ (p : Nat) (hp : p + 1 < k) (x : Fin k → X),
      T x = -T (x ∘ Equiv.swap ⟨p, by omega⟩ ⟨p + 1, hp⟩))
    (σ : Equiv.Perm (Fin k)) (x : Fin k → X) :
    T (x ∘ σ) = signC σ • T x := by
  apply perm_of_adjacent (fun σ => ∀ x, T (x ∘ σ) = signC σ • T x) _ _ _ σ x
  · intro x
    simp [signC]
  · intro σ τ hσ hτ x
    change T ((x ∘ σ) ∘ τ) = signC (σ * τ) • T x
    rw [hτ, hσ, minor_signC_mul, smul_smul, mul_comm (signC τ)]
  · intro p hp x
    have hn : (⟨p, by omega⟩ : Fin k) ≠ ⟨p + 1, hp⟩ := by
      intro h
      have := congrArg Fin.val h
      change p = p + 1 at this
      omega
    rw [minor_signC_swap hn, neg_smul, one_smul]
    simpa only [neg_neg] using (congrArg Neg.neg (hadj p hp x)).symm

private theorem columnMinor_alternating {k : Nat} (D : MatrixAction n V)
    (R C : Fin k → Fin (n + 2)) (u : Complex) (τ : Equiv.Perm (Fin k)) :
    columnMinor D R (C ∘ τ) u = signC τ • columnMinor D R C u := by
  refine alternating_of_adjacent (fun C => columnMinor D R C u) ?_ τ C
  intro p hp C
  have h : p + 2 ≤ k := by omega
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le h
  exact columnMinor_adjacent_swap D (p := p) (q := q) R C u

private theorem rowMinor_alternating {k : Nat} (D : MatrixAction n V)
    (R C : Fin k → Fin (n + 2)) (u : Complex) (σ : Equiv.Perm (Fin k)) :
    rowMinor D (R ∘ σ) C u = signC σ • rowMinor D R C u := by
  refine alternating_of_adjacent (fun R => rowMinor D R C u) ?_ σ R
  intro p hp R
  have h : p + 2 ≤ k := by omega
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le h
  exact rowMinor_adjacent_swap D (p := p) (q := q) R C u

private noncomputable def minorWord (D : MatrixAction n V) {k : Nat}
    (R C : Fin k → Fin (n + 2)) (s : Fin k → Complex)
    (σ τ : Equiv.Perm (Fin k)) : Module.End Complex V :=
  (List.ofFn (fun j => entry D (R (σ j)) (C (τ j)) (s j))).prod

private noncomputable def doubleMinor (D : MatrixAction n V) {k : Nat}
    (R C : Fin k → Fin (n + 2)) (s : Fin k → Complex) : Module.End Complex V :=
  ∑ σ : Equiv.Perm (Fin k), ∑ τ : Equiv.Perm (Fin k),
    (signC σ * signC τ) • minorWord D R C s σ τ

private theorem paired_shifts (D : MatrixAction n V) {p q : Nat}
    (R C : Fin (p + 2 + q) → Fin (n + 2)) (s : Fin (p + 2 + q) → Complex)
    (σ τ : Equiv.Perm (Fin (p + 2 + q))) :
    let a : Fin (p + 2 + q) := ⟨p, by omega⟩
    let b : Fin (p + 2 + q) := ⟨p + 1, by omega⟩
    let e := Equiv.swap a b
    minorWord D R C s σ τ + minorWord D R C s (σ * e) (τ * e) =
      minorWord D R C (s ∘ e) σ τ + minorWord D R C (s ∘ e) (σ * e) (τ * e) := by
  intro a b e
  have hpre (j : Fin p) : e ⟨j.val, by have := j.isLt; omega⟩ =
      ⟨j.val, by have := j.isLt; omega⟩ := adjacent_fix _ (Or.inl j.isLt)
  have hpost (j : Fin q) : e ⟨p + 2 + j.val, by have := j.isLt; omega⟩ =
      ⟨p + 2 + j.val, by have := j.isLt; omega⟩ :=
    adjacent_fix _ (Or.inr (by change p + 1 < p + 2 + j.val; omega))
  have ha : e (⟨p, by omega⟩ : Fin (p + 2 + q)) = ⟨p + 1, by omega⟩ := Equiv.swap_apply_left _ _
  have hb : e (⟨p + 1, by omega⟩ : Fin (p + 2 + q)) = ⟨p, by omega⟩ := Equiv.swap_apply_right _ _
  simp only [minorWord, minor_split_adjacent_prod, Equiv.Perm.mul_apply, Function.comp_apply,
    hpre, hpost, ha, hb, ← add_mul, ← mul_add]
  rw [symmetric_shifts]

private theorem doubleMinor_adjacent_shifts (D : MatrixAction n V) {p q : Nat}
    (R C : Fin (p + 2 + q) → Fin (n + 2)) (s : Fin (p + 2 + q) → Complex) :
    let a : Fin (p + 2 + q) := ⟨p, by omega⟩
    let b : Fin (p + 2 + q) := ⟨p + 1, by omega⟩
    doubleMinor D R C (s ∘ Equiv.swap a b) = doubleMinor D R C s := by
  classical
  intro a b
  let e := Equiv.swap a b
  let F := fun (t : Fin (p + 2 + q) → Complex) (σ τ : Equiv.Perm (Fin (p + 2 + q))) =>
    (signC σ * signC τ) • minorWord D R C t σ τ
  have hsign (σ τ : Equiv.Perm (Fin (p + 2 + q))) :
      signC (σ * e) * signC (τ * e) = signC σ * signC τ := by
    rw [minor_signC_mul, minor_signC_mul, mul_mul_mul_comm, signC_mul_self, mul_one]
  have hpair (σ τ : Equiv.Perm (Fin (p + 2 + q))) :
      F s σ τ + F s (σ * e) (τ * e) =
        F (s ∘ e) σ τ + F (s ∘ e) (σ * e) (τ * e) := by
    simp only [F, hsign, ← smul_add]
    exact congrArg (fun T : Module.End Complex V => (signC σ * signC τ) • T)
      (paired_shifts D R C s σ τ)
  have hreindex (t : Fin (p + 2 + q) → Complex) :
      (∑ σ : Equiv.Perm (Fin (p + 2 + q)), ∑ τ : Equiv.Perm (Fin (p + 2 + q)),
        F t (σ * e) (τ * e)) = ∑ σ, ∑ τ, F t σ τ := by
    calc
      _ = ∑ σ : Equiv.Perm (Fin (p + 2 + q)), ∑ τ, F t (σ * e) τ :=
        Finset.sum_congr rfl fun σ _ => Equiv.sum_comp (Equiv.mulRight e) (F t (σ * e))
      _ = _ := Equiv.sum_comp (Equiv.mulRight e) (fun σ => ∑ τ, F t σ τ)
  have htotal :
      (∑ σ : Equiv.Perm (Fin (p + 2 + q)), ∑ τ : Equiv.Perm (Fin (p + 2 + q)),
        (F s σ τ + F s (σ * e) (τ * e))) =
      ∑ σ, ∑ τ, (F (s ∘ e) σ τ + F (s ∘ e) (σ * e) (τ * e)) :=
    Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => hpair σ τ
  simp_rw [Finset.sum_add_distrib] at htotal
  rw [hreindex, hreindex] at htotal
  change (∑ σ, ∑ τ, F (s ∘ e) σ τ) = ∑ σ, ∑ τ, F s σ τ
  apply (smul_right_injective (Module.End Complex V) (show (2 : Complex) ≠ 0 by norm_num))
  simpa only [two_smul] using htotal.symm

private theorem doubleMinor_perm_shifts {k : Nat} (D : MatrixAction n V)
    (R C : Fin k → Fin (n + 2)) (s : Fin k → Complex) (e : Equiv.Perm (Fin k)) :
    doubleMinor D R C (s ∘ e) = doubleMinor D R C s := by
  apply perm_of_adjacent (fun e => ∀ s, doubleMinor D R C (s ∘ e) = doubleMinor D R C s)
    _ _ _ e s
  · intro s
    rfl
  · intro e f he hf s
    change doubleMinor D R C ((s ∘ e) ∘ f) = doubleMinor D R C s
    rw [hf, he]
  · intro p hp s
    have h : p + 2 ≤ k := by omega
    obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le h
    exact doubleMinor_adjacent_shifts D (p := p) (q := q) R C s


private theorem ofFn_reverse_revPerm {k : Nat} {A : Type*} (f : Fin k → A) :
    (List.ofFn f).reverse = List.ofFn (f ∘ Fin.revPerm) := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp only [List.getElem_reverse, List.getElem_ofFn, List.length_ofFn, Function.comp_apply]
    congr 1
    apply Fin.ext
    simp [Fin.revPerm, Fin.val_rev]
    omega

private theorem sum_const_perm {k : Nat} (T : Module.End Complex V) :
    (∑ _σ : Equiv.Perm (Fin k), T) = (k.factorial : Complex) • T := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    Nat.cast_smul_eq_nsmul]

private theorem doubleMinor_column {k : Nat} (D : MatrixAction n V)
    (R C : Fin k → Fin (n + 2)) (u : Complex) :
    doubleMinor D R C (fun j => u - (j.val : Complex)) =
      (k.factorial : Complex) • columnMinor D R C u := by
  classical
  unfold doubleMinor
  rw [Finset.sum_comm]
  calc
    _ = ∑ τ : Equiv.Perm (Fin k), signC τ • columnMinor D R (C ∘ τ) u := by
      apply Finset.sum_congr rfl
      intro τ _
      unfold columnMinor
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro σ _
      rw [smul_smul, mul_comm]
      rfl
    _ = ∑ _τ : Equiv.Perm (Fin k), columnMinor D R C u := by
      apply Finset.sum_congr rfl
      intro τ _
      rw [columnMinor_alternating, smul_smul, signC_mul_self, one_smul]
    _ = _ := sum_const_perm _

private theorem doubleMinor_reverse_word {k : Nat} (D : MatrixAction n V)
    (R C : Fin k → Fin (n + 2)) (s : Fin k → Complex) :
    doubleMinor D R C (s ∘ Fin.revPerm) =
      ∑ σ : Equiv.Perm (Fin k), ∑ τ : Equiv.Perm (Fin k),
        (signC σ * signC τ) •
          (List.ofFn (fun j => entry D (R (σ j)) (C (τ j)) (s j))).reverse.prod := by
  classical
  let r : Equiv.Perm (Fin k) := Fin.revPerm
  let F := fun (σ τ : Equiv.Perm (Fin k)) =>
    (signC σ * signC τ) • minorWord D R C (s ∘ r) σ τ
  change (∑ σ, ∑ τ, F σ τ) = _
  calc
    _ = ∑ σ : Equiv.Perm (Fin k), ∑ τ : Equiv.Perm (Fin k), F (σ * r) (τ * r) := by
      symm
      calc
        _ = ∑ σ : Equiv.Perm (Fin k), ∑ τ, F (σ * r) τ :=
          Finset.sum_congr rfl fun σ _ => Equiv.sum_comp (Equiv.mulRight r) (F (σ * r))
        _ = _ := Equiv.sum_comp (Equiv.mulRight r) (fun σ => ∑ τ, F σ τ)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro σ _
      apply Finset.sum_congr rfl
      intro τ _
      simp only [F, minor_signC_mul, mul_mul_mul_comm (signC σ) (signC r) (signC τ) (signC r),
        signC_mul_self, mul_one, minorWord, ofFn_reverse_revPerm]
      rfl

private theorem doubleMinor_row {k : Nat} (D : MatrixAction n V)
    (R C : Fin k → Fin (n + 2)) (u : Complex) :
    doubleMinor D R C ((fun j : Fin k => u - (j.val : Complex)) ∘ Fin.revPerm) =
      (k.factorial : Complex) • rowMinor D R C u := by
  classical
  rw [doubleMinor_reverse_word]
  calc
    _ = ∑ σ : Equiv.Perm (Fin k), signC σ • rowMinor D (R ∘ σ) C u := by
      apply Finset.sum_congr rfl
      intro σ _
      unfold rowMinor
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro τ _
      rw [smul_smul]
      rfl
    _ = ∑ _σ : Equiv.Perm (Fin k), rowMinor D R C u := by
      apply Finset.sum_congr rfl
      intro σ _
      rw [rowMinor_alternating, smul_smul, signC_mul_self, one_smul]
    _ = _ := sum_const_perm _

/-- The two ordered quantum-minor expansions in Molev (2.26) and (2.27).
Averaging over the other axis gives two signed sums. Reversing the word
reindexes both assignments, so only the order of the slot shifts differs. -/
theorem columnMinor_eq_rowMinor (D : MatrixAction n V) {k : Nat}
    (R C : Fin k → Fin (n + 2)) (u : Complex) :
    columnMinor D R C u = rowMinor D R C u := by
  have hk : (k.factorial : Complex) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero k
  apply smul_right_injective (Module.End Complex V) hk
  change (k.factorial : Complex) • columnMinor D R C u =
    (k.factorial : Complex) • rowMinor D R C u
  rw [← doubleMinor_column, ← doubleMinor_row, doubleMinor_perm_shifts]

end
end MolevCapelliEvaluationSupport

#print axioms MolevCapelliEvaluationSupport.columnMinor_eq_rowMinor

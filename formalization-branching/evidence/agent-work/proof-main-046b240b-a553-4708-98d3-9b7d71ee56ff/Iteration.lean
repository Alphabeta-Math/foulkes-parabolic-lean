
private def Interlaces (γ : Fin (n + 2) → Int) (μ : Fin (n + 1) → Int) : Prop :=
  ∀ i, γ i.succ ≤ μ i ∧ μ i ≤ γ i.castSucc

private theorem interlaces_antitone {γ : Fin (n + 2) → Int} (hγ : Antitone γ)
    {μ : Fin (n + 1) → Int} (hμ : Interlaces γ μ) : Antitone μ := by
  intro a b hab
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · have hidx : a.succ ≤ b.castSucc := hlt
    exact (hμ b).2.trans ((hγ hidx).trans (hμ a).1)

private def decrease (μ : Fin (n + 1) → Int) (i : Fin (n + 1)) (q : Nat) :
    Fin (n + 1) → Int := fun j => μ j - if j = i then (q : Int) else 0

private def BranchState (D : MatrixAction n V) (γ : Fin (n + 2) → Int)
    (μ : Fin (n + 1) → Int) (v : V) : Prop :=
  LeviHighest (rotate D) μ v ∧ v ≠ 0 ∧ (μ 0 = γ 0 → root D 1 0 v = 0)

-- Molev's Lemmas 2.5 and 2.6 give the highest vector and nonvanishing.
-- We prove nonvanishing at each step using (2.25) in reverse, so the
-- interlacing bounds are available at precisely the point they are needed.
private theorem lower_once (D : MatrixAction n V) (γ : Fin (n + 2) → Int)
    (hγ : Antitone γ) (hcap : CapelliActs (rotate D) γ)
    (μ : Fin (n + 1) → Int) (v : V) (hμ : Interlaces γ μ)
    (hv : BranchState D γ μ v) (i : Fin (n + 1)) (hlo : γ i.succ ≤ μ i - 1) :
    BranchState D γ (decrease μ i 1) (rotatedLowerer D i v) := by
  rcases hv with ⟨⟨hdiag, hpos⟩, hne, hmax⟩
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro a
    rw [rotate_levi_root] at hdiag ⊢
    have hw := lowering_weight D a.succ i
    change root D a.succ a.succ * rotatedLowerer D i -
      rotatedLowerer D i * root D a.succ a.succ =
        (delta a.succ 0 - delta a.succ i.succ) • rotatedLowerer D i at hw
    have h := weighted_apply hw (hdiag a)
    have hweight : delta a.succ 0 - delta a.succ i.succ + (μ a : Complex) =
        (decrease μ i 1 a : Complex) := by
      by_cases e : a = i
      · subst a
        simp only [decrease, if_true, Int.natCast_one, Int.cast_sub, Int.cast_one, delta,
          if_neg (Fin.succ_ne_zero i), zero_sub]
        ring
      · simp [delta, decrease, e, Fin.succ_ne_zero]
    rwa [hweight] at h
  · intro a b hab
    rw [← lowerer_rotate]
    exact MolevNormalizedLowererHighestness (rotate D) μ v ⟨hdiag, hpos⟩ i a b hab
  · intro hzero
    have ht : μ i = (μ i - 1) + 1 := by omega
    have h := raise_after_lower (rotate D) γ hcap μ v (interlaces_antitone hγ hμ)
      ⟨hdiag, hpos⟩ i (μ i - 1) ht
    have hhi : μ i - 1 < γ i.castSucc := by have := (hμ i).2; omega
    have hscalar : ((-(∏ j : Fin (n + 2),
        (μ i - 1 - (i.val : Int) - (γ j - (j.val : Int)))) : Int) : Complex) ≠ 0 := by
      exact_mod_cast raising_scalar_ne_zero γ hγ i (μ i - 1) hlo hhi
    rw [lowerer_rotate, hzero, map_zero] at h
    exact (smul_ne_zero hscalar hne) h.symm
  · intro h
    have hi : i ≠ 0 := by
      rintro rfl
      have hu := (hμ 0).2
      change μ 0 ≤ γ 0 at hu
      simp [decrease] at h
      omega
    have hvmax : μ 0 = γ 0 := by simpa [decrease, Ne.symm hi] using h
    have hd (j : Fin (n + 1)) : root D j.succ j.succ v = (μ j : Complex) • v := by
      rw [← rotate_levi_root]
      exact hdiag j
    have hp (j : Fin (n + 1)) (hj : j ≠ 0) : root D 1 j.succ v = 0 := by
      have hjpos : (0 : Fin (n + 1)) < j := lt_of_le_of_ne (Fin.zero_le _) hj.symm
      exact (rotate_levi_root D 0 j).symm ▸ hpos 0 j hjpos
    have hcomm := first_raise_lowering_tail D i hi v (fun j => (μ j : Complex)) hd hp
    change root D 1 0 (rotatedLowerer D i v) = rotatedLowerer D i (root D 1 0 v) at hcomm
    rw [hcomm, hmax hvmax, map_zero]

private theorem lower_power (D : MatrixAction n V) (γ : Fin (n + 2) → Int)
    (hγ : Antitone γ) (hcap : CapelliActs (rotate D) γ)
    (μ : Fin (n + 1) → Int) (v : V) (hμ : Interlaces γ μ)
    (hv : BranchState D γ μ v) (i : Fin (n + 1)) (q : Nat)
    (hlo : γ i.succ ≤ μ i - (q : Int)) :
    BranchState D γ (decrease μ i q) ((rotatedLowerer D i ^ q) v) := by
  induction q with
  | zero => simpa [decrease, one_apply] using hv
  | succ q ih =>
    have hcast : ((q + 1 : Nat) : Int) = (q : Int) + 1 := by simp
    have hrow : Interlaces γ (decrease μ i q) := by
      intro j
      by_cases e : j = i
      · subst j
        have hu := (hμ i).2
        simp only [decrease, if_true]
        omega
      · simpa [decrease, e] using hμ j
    have hsteps : decrease (decrease μ i q) i 1 = decrease μ i (q + 1) := by
      funext j
      by_cases e : j = i <;> simp [decrease, e, sub_sub]
    have hnext := lower_once D γ hγ hcap (decrease μ i q) ((rotatedLowerer D i ^ q) v)
      hrow (ih (by omega)) i (by simp only [decrease, if_true]; omega)
    rw [hsteps] at hnext
    simpa only [pow_succ', mul_apply_eq_comp] using hnext

-- Molev (2.27) multiplies in increasing order, so the proof processes
-- the suffix before the next factor. Only the processed coordinates
-- have moved from γ to the requested Levi row.
private theorem lower_list (D : MatrixAction n V) (γ : Fin (n + 2) → Int)
    (hγ : Antitone γ) (hcap : CapelliActs (rotate D) γ)
    (μ : Fin (n + 1) → Int) (hμ : Interlaces γ μ) (top : V)
    (htop : BranchState D γ (fun i => γ i.castSucc) top)
    (l : List (Fin (n + 1))) (hl : l.Nodup) :
    BranchState D γ (fun j => if j ∈ l then μ j else γ j.castSucc)
      ((l.map (fun i => rotatedLowerer D i ^ (γ i.castSucc - μ i).toNat)).prod top) := by
  induction l with
  | nil => simpa [one_apply] using htop
  | cons i l ih =>
    have hi := (List.nodup_cons.mp hl).1
    let ν : Fin (n + 1) → Int := fun j => if j ∈ l then μ j else γ j.castSucc
    let q := (γ i.castSucc - μ i).toNat
    have hq : (q : Int) = γ i.castSucc - μ i :=
      Int.toNat_of_nonneg (sub_nonneg.mpr (hμ i).2)
    have hν : Interlaces γ ν := by
      intro j
      by_cases hj : j ∈ l
      · simpa [ν, hj] using hμ j
      · simpa [ν, hj] using hγ (show j.castSucc ≤ j.succ from Nat.le_succ j.val)
    have hiweight : ν i = γ i.castSucc := if_neg hi
    have hlow : γ i.succ ≤ ν i - (q : Int) := by
      rw [hiweight, hq, sub_sub_cancel]
      exact (hμ i).1
    have hstep := lower_power D γ hγ hcap ν _ hν (ih (List.nodup_cons.mp hl).2) i q hlow
    have hnew : decrease ν i q = fun j => if j ∈ i :: l then μ j else γ j.castSucc := by
      funext j
      by_cases e : j = i
      · subst j
        simp [decrease, hiweight, hq]
      · simp [decrease, ν, e]
    rw [hnew] at hstep
    simpa only [List.map_cons, List.prod_cons, mul_apply_eq_comp, q] using hstep

private theorem lower_word (D : MatrixAction n V) (γ : Fin (n + 2) → Int)
    (hγ : Antitone γ) (hcap : CapelliActs (rotate D) γ)
    (μ : Fin (n + 1) → Int) (hμ : Interlaces γ μ) (top : V)
    (htop : BranchState D γ (fun i => γ i.castSucc) top) :
    BranchState D γ μ
      ((List.ofFn (fun i => rotatedLowerer D i ^ (γ i.castSucc - μ i).toNat)).prod top) := by
  simpa only [List.mem_finRange, if_true, ← List.ofFn_eq_map] using
    lower_list D γ hγ hcap μ hμ top (List.finRange (n + 1)) (List.nodup_finRange _)

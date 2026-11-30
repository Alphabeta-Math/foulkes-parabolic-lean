open BranchingRaisingChecks in
by
  intro n
  -- The retained empty-tail calculation uses the primitive sl₂ string.
  by_cases hn : n = 0
  · subst n
    exact reviewedRankTwo
  intro V _ _ ρ hPolynomial hirr γ c hγ _ hc p s S k b _a _ X F _E _H _W form
    _ _ _ _ axis top htop hdiag hpos μ shiftedDiagonal lowering ξ A
  -- Xiao (1) uses only the differentiated action. The Hermitian form
  -- enters the subsequent norm calculation in Xiao (2).
  let hρ := TauCeti.IsPolynomialRep.isRationalRep hPolynomial
  let D := hρ.differential
  have hdiag' (i : Fin (n + 2)) : root (rotate D) i i top = (γ i : Complex) • top := by
    simpa only [rotate_root, rotate_axis] using hdiag i
  have hpos' (i j : Fin (n + 2)) (hij : i < j) : root (rotate D) i j top = 0 := by
    simpa only [rotate_root, rotate_axis] using hpos i j hij
  have hcap : CapelliActs (rotate D) γ :=
    MolevCapelliScalarAction (n + 2) V (rotate D) (fun i => (γ i : Complex)) top htop
      hdiag' hpos' (fun U hU hstable => cyclic_units ρ hρ hirr top htop U hU hstable)
  have htopState : BranchState D γ (fun i => γ i.castSucc) top := by
    refine ⟨⟨fun i => hdiag' i.castSucc, fun i j hij => hpos' i.castSucc j.castSucc hij⟩,
      htop, fun _ => ?_⟩
    have h := hpos' (0 : Fin (n + 1)).castSucc (Fin.last (n + 1)) (by
      change 0 < n + 1
      omega)
    rw [rotate_root, rotate_castSucc, finRotate_last] at h
    exact h
  have hrow (B : Int) (hlo : γ 1 ≤ B) (hhi : B ≤ γ 0) : Interlaces γ (μ B) := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact ⟨hlo, hhi⟩
    · exact ⟨(hc j).2, (hc j).1⟩
  have hbranch (B : Int) (hlo : γ 1 ≤ B) (hhi : B ≤ γ 0) :
      BranchState D γ (μ B) (ξ B) :=
    lower_word D γ hγ hcap (μ B) (hrow B hlo hhi) top htopState
  refine ⟨lowerBound γ c hγ (fun j => (hc j).1), ?_, ?_, ?_⟩
  · intro B hlo hhi
    have hv := hbranch B hlo hhi
    refine ⟨hv.2.1, ?_, ?_, ?_⟩
    · intro i
      have h : root (rotate D) i.castSucc i.castSucc (ξ B) = (μ B i : Complex) • ξ B :=
        hv.1.1 i
      rw [rotate_levi_root] at h
      exact h
    · intro i j hij
      have h : root (rotate D) i.castSucc j.castSucc (ξ B) = 0 := hv.1.2 i j hij
      rw [rotate_levi_root] at h
      exact h
    · intro hlt
      -- Xiao (1), from Molev (2.28). The first lowerer is literally
      -- leftmost, so the identity needs no reordering of the word.
      have hnextlo : γ 1 ≤ B + 1 := by omega
      have hnexthi : B + 1 ≤ γ 0 := by omega
      have hvnext := hbranch (B + 1) hnextlo hnexthi
      have h := raise_after_lower (rotate D) γ hcap (μ (B + 1)) (ξ (B + 1))
        (interlaces_antitone hγ (hrow (B + 1) hnextlo hnexthi)) hvnext.1 0 B rfl
      rw [raiser_zero, lowerer_rotate] at h
      have hstep : rotatedLowerer D 0 (ξ (B + 1)) = ξ B :=
        firstLoweringStep γ c lowering top B hlt
      rw [hstep] at h
      simp only [Fin.val_zero, Int.natCast_zero, sub_zero, first_raising_scalar] at h
      exact h
  · exact (hbranch (γ 0) (hγ (Fin.zero_le _)) le_rfl).2.2 rfl
  · intro i j hij
    exact positiveLeviRootCommutes D i j hij

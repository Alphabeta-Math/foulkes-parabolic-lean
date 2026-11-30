by
  intro γ c index p s S k b a μ V _ _ _ ρ hirr hpoly htop form hsym hpos hunit dE hadj
    F E H gW W
  -- Xiao's setup on p. 1: the concrete highest weight is dominant and
  -- nonnegative, and the two tail entries interlace the adjacent coordinates.
  have hγ : Antitone γ := by
    rw [Fin.antitone_iff_succ_le]
    intro i
    fin_cases i <;> decide
  have hγnonneg (i : Fin 4) : 0 ≤ γ i := by
    fin_cases i <;> decide
  have hc (j : Fin 2) :
      γ (Fin.castSucc (Fin.succ j)) ≥ c j ∧ c j ≥ γ (Fin.succ (Fin.succ j)) := by
    fin_cases j <;> decide
  have hp : p = 6 := rfl
  have hS : S = 2 := by
    change Finset.sum Finset.univ s = 2
    rw [Fin.sum_univ_two]
    rfl
  have hk : k = 4 := by
    change p - S = 4
    rw [hp, hS]
    decide
  have hk₀ : 0 ≤ k := by
    rw [hk]
    decide
  have hb₀ : b 0 = 2 := rfl
  have hb₁ : b 1 = 4 := rfl
  -- InitialWeylRootPowerOverlap packages Xiao's Steps (1)–(6).
  -- Specialize the calculation at rank four with the same representation,
  -- Hermitian form and adjoint action.
  obtain ⟨hgW, hW, htail, hoverlap⟩ :=
    InitialWeylRootPowerOverlap 2 γ hγ hγnonneg V ρ hirr hpoly htop
      form hsym hpos hunit hadj c hc hk₀
  refine ⟨hp, hS, hk, hb₀, hb₁, ?_, hgW, hW, ?_⟩
  · intro j
    exact ⟨(htail j).1, (htail j).2.1, (htail j).2.2.1⟩
  · intro w hwnorm hwweight hwhigh
    obtain ⟨hHw, hpair, _⟩ := hoverlap w hwnorm hwweight hwhigh
    refine ⟨hHw, ?_⟩
    -- Page 4 regression in (6): both rising factorials have length one.
    -- Keep the finite product explicit until splitting it into its two factors.
    dsimp only at hpair
    rw [Fin.prod_univ_two] at hpair
    have hpower :
        Int.toNat (γ 0 - γ 1 - Finset.sum Finset.univ
          (fun j : Fin 2 => c j - γ (Fin.succ (Fin.succ j)))) = 4 :=
      congrArg Int.toNat hk
    rw [hpower] at hpair
    dsimp only [W, gW, F, dE]
    -- Matching the rank-specialized differential needs a local recursion bound.
    set_option maxRecDepth 1200 in
    refine hpair.trans ?_
    change (-1 : Complex) ^ (2 : Nat) * ((720 : Nat) : Complex) /
      (((2 : Nat) : Complex) * ((4 : Nat) : Complex)) = 90
    norm_num

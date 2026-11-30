(open RootPowerLeviHighestVectorsDetail TauCeti Representation in
by
  classical
  intro n γ hγ hγnonneg V _ _ _ ρ hirr hpoly htop B hsym hpos hunit
    dE hadj F E H gW W c hc p s S k bTail aTail hk μ
  let hρ := IsPolynomialRep.isRationalRep hpoly
  -- Xiao's setup on page 1 supplies the signed Weyl word, tail bounds, and
  -- the H-eigenvalue on the initial line. The line characterization identifies w.
  obtain ⟨hgW, hW, htail, L, ⟨_, hL, _, hH⟩, _⟩ :=
    InitialLeviHighestLine n γ hγ hγnonneg V ρ hirr hpoly htop B hsym hpos hunit hadj c hc hk
  refine ⟨hgW, hW, htail, ?_⟩
  intro w hwnorm hwweight hwhigh
  refine ⟨hH w ((hL w).mpr ⟨hwweight, hwhigh⟩), ?_⟩
  -- Xiao (4) supplies nonvanishing for both exponents under the two-power bound.
  have hnonzero : ∀ r t : ℕ, (r : ℤ) + (t : ℤ) ≤ k → (F ^ r) w ≠ 0 :=
    (RootStringNormMoments n γ hγ hγnonneg V ρ hirr hpoly htop
      B hsym hpos hunit hadj c hc hk w hwnorm hwweight hwhigh).2.2.1
  let weights : ℕ → Fin (n + 2) → ℤ := fun r =>
    Fin.cons (γ 0 - S - (r : ℤ)) (Fin.cons (γ 1 + (r : ℤ)) c)
  -- Xiao (1) and the changed-Levi argument on page 4 use the commuting
  -- matrix units. The full torus weight follows from the linear coefficient
  -- of the root subgroup, so the induction tracks the omitted axis too.
  have hpower (r : ℕ) : (F ^ r) w ∈ weightSpace ρ (weights r) ∧
      ∀ i j : Fin (n + 2), i ≠ 0 → i < j → dE i j ((F ^ r) w) = 0 := by
    induction r with
    | zero =>
      simpa [weights, μ] using And.intro hwweight hwhigh
    | succ r ih =>
      rw [pow_succ', mul_apply_eq_comp]
      constructor
      · have hshift : weights (r + 1) =
            weights r + (Pi.single (1 : Fin (n + 2)) 1 - Pi.single 0 1) := by
          funext i
          refine Fin.cases ?_ (Fin.cases ?_ ?_) i
          · simp [weights]
            omega
          · simp [weights, Fin.zero_ne_one.symm]
            omega
          · intro j
            simp [weights, Fin.succ_succ_ne_one, Fin.succ_ne_zero]
        rw [hshift]
        exact lowerWeight hρ ih.1
      · intro i j hi hij
        have hcomm : Commute (dE i j) F := commuteLowering hρ.differential hi hij
        change ((dE i j * F) ((F ^ r) w)) = 0
        rw [hcomm.eq, mul_apply_eq_comp, ih.2 i j hi hij, map_zero]
  intro b d hbd _ v_b z_d μ_b ν_d
  have hbd' : (d : ℤ) + (b : ℤ) ≤ k := by rwa [add_comm]
  refine ⟨⟨hnonzero b d hbd, (hpower b).1, (hpower b).2⟩, ?_, ?_, ?_⟩
  · intro hz
    apply hnonzero d b hbd'
    have h := congrArg (ρ gW⁻¹) hz
    change ρ gW⁻¹ (ρ gW ((F ^ d) w)) = ρ gW⁻¹ 0 at h
    rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, map_zero] at h
    exact h
  · -- Page 4 swaps the two coordinates by conjugating the diagonal torus.
    have hswap : weights d ∘ Equiv.swap (1 : Fin (n + 2)) 0 = ν_d := by
      funext i
      refine Fin.cases ?_ (Fin.cases ?_ ?_) i
      · simp [weights, ν_d]
      · simp [weights, ν_d]
      · intro j
        simp [weights, ν_d, Equiv.swap_apply_of_ne_of_ne (Fin.succ_succ_ne_one j)
          (Fin.succ_ne_zero _)]
    rw [← hswap]
    exact weylWeight ρ Fin.zero_ne_one.symm (hpower d).1
  · -- Page 4 leaves the root-vector signs implicit. Multiplying by the
    -- checked Weyl block gives the minus sign on the shared axis. Tail roots
    -- commute with the Weyl element. We transport fixation at all parameters
    -- and then apply the differential criterion.
    exact weylHighest hρ (hpower d).2 hgW
)

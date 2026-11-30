section
open TauCeti Finset Representation

/-- The signed Weyl word in the page 1 setup. Only the first two axes change. -/
private theorem initialWeylMatrix {r : ℕ} {i j : Fin r} (hij : i ≠ j) :
    (transvectionWeylElement (A := ℂ) hij : Matrix (Fin r) (Fin r) ℂ) =
      1 - Matrix.single j j 1 - Matrix.single i i 1 +
        Matrix.single i j 1 - Matrix.single j i 1 := by
  have hA : Matrix.single i j (1 : ℂ) * Matrix.single i j 1 = 0 :=
    Matrix.single_mul_single_of_ne (c := 1) i j i hij.symm 1
  have hAB : Matrix.single i j (1 : ℂ) * Matrix.single j i 1 = Matrix.single i i 1 := by
    rw [Matrix.single_mul_single_same, mul_one]
  have hBA : Matrix.single j i (1 : ℂ) * Matrix.single i j 1 = Matrix.single j j 1 := by
    rw [Matrix.single_mul_single_same, mul_one]
  have hABA : Matrix.single i i (1 : ℂ) * Matrix.single i j 1 = Matrix.single i j 1 := by
    rw [Matrix.single_mul_single_same, mul_one]
  rw [transvectionWeylElement_def]
  simp only [Units.val_mul, coe_transvectionUnit_eq_one_add_single, ← Matrix.single_neg, ← sub_eq_add_neg]
  let A := Matrix.single i j (1 : ℂ)
  let B := Matrix.single j i (1 : ℂ)
  change (1 + A) * (1 - B) * (1 + A) = _
  calc
    _ = 1 + A + A - B - A * B + A * A - B * A - (A * B) * A := by noncomm_ring
    _ = _ := by
      dsimp [A, B]
      rw [hA, hAB, hBA, hABA]
      abel

/-- The all-row version of the starting line. The block restriction is conjugated by
the cycle used before (1). The central torus supplies the omitted coordinate. -/
theorem branchingLeviHighestLineOfInterlaces {n : ℕ} {V : Type*}
    [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ (GL (Fin (n+2)) ℂ) V} [ρ.IsIrreducible]
    (hρ : IsRationalRep ρ) {γ : Fin (n+2) → ℤ} (hγ : Antitone γ)
    {v : V} (hv0 : v ≠ 0) (hv : v ∈ weightSpace ρ γ)
    (hroot : ∀ (i j : Fin (n+2)) (hij : i < j) (t : ℂ), ρ (transvectionUnit hij.ne t) v = v)
    (μ : Fin (n+1) → ℤ) (hμ : Interlaces γ μ) :
    ∃ w : V, w ≠ 0 ∧
      ∀ x : V, x ∈ (ℂ ∙ w : Submodule ℂ V) ↔
        x ∈ weightSpace ρ (Fin.cons ((∑ i, γ i) - ∑ i, μ i) μ) ∧
        ∀ i j : Fin (n+2), i ≠ 0 → i < j →
          hρ.differential (Matrix.single i j 1) x = 0 := by
  let g := permutationGL (k := ℂ) (finRotate (n+2))
  obtain ⟨u, hu0, hu⟩ := initialBlockHighestLine hρ ⟨γ, hγ⟩ hv0 hv hroot ⟨μ, hμ.antitone⟩ hμ
  have hleft (x : V) : ρ g⁻¹ (ρ g x) = x := by
    rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one]
    rfl
  have hright (x : V) : ρ g (ρ g⁻¹ x) = x := by
    rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one]
    rfl
  have hmem (x : V) : ρ g x ∈ (ℂ ∙ (ρ g u) : Submodule ℂ V) ↔
      x ∈ (ℂ ∙ u : Submodule ℂ V) := by
    rw [Submodule.mem_span_singleton, Submodule.mem_span_singleton]
    constructor
    · rintro ⟨a, ha⟩
      exact ⟨a, by simpa only [map_smul, hleft] using congrArg (ρ g⁻¹) ha⟩
    · rintro ⟨a, ha⟩
      exact ⟨a, by simpa only [map_smul] using congrArg (ρ g) ha⟩
  have hweight (x : V) :
      x ∈ weightSpace (ρ.comp (glBlockSucc ℂ (n+1))) μ ↔
      ρ g x ∈ weightSpace ρ (Fin.cons ((∑ i, γ i) - ∑ i, μ i) μ) := by
    rw [initialBlockWeight hv0 hv]
    have h := mem_weightSpace_comp_perm_iff ρ (finRotate (n+2))
      (Fin.snoc μ ((∑ i, γ i) - ∑ i, μ i)) x
    rw [show ((finRotate (n+2))⁻¹ : Equiv.Perm _) = (finRotate (n+2)).symm from rfl,
      initialCycleWeight] at h
    exact h.symm
  have hhighest (x : V) :
      (∀ (i j : Fin (n+1)) (hij : i < j) (t : ℂ),
        ρ (glBlockSucc ℂ (n+1) (transvectionUnit hij.ne t)) x = x) ↔
      (∀ i j : Fin (n+2), i ≠ 0 → i < j →
        hρ.differential (Matrix.single i j 1) (ρ g x) = 0) := by
    have hcycle := initialCycleHighest ρ x
    change (∀ (i j : Fin (n+1)) (hij : i < j) (t : ℂ),
      ρ (glBlockSucc ℂ (n+1) (transvectionUnit hij.ne t)) x = x) ↔
      (∀ (i j : Fin (n+2)) (_hi : i ≠ 0) (hij : i < j) (t : ℂ),
        ρ (transvectionUnit hij.ne t) (ρ g x) = ρ g x) at hcycle
    rw [hcycle]
    constructor
    · exact fun h i j hi hij => (initialRootFixes hρ hij.ne _).mpr (h i j hi hij)
    · exact fun h i j hi hij => (initialRootFixes hρ hij.ne _).mp (h i j hi hij)
  refine ⟨ρ g u, fun h => hu0 ?_, fun x => ?_⟩
  · simpa only [map_zero, hleft] using congrArg (ρ g⁻¹) h
  · have h := (hmem (ρ g⁻¹ x)).trans (hu (ρ g⁻¹ x))
    rw [hright] at h
    rw [h, hweight, hhighest, hright]

private theorem initialNormalize {V : Type*} [AddCommGroup V] [Module ℂ V]
    (B : V →ₛₗ[starRingEnd ℂ] V →ₗ[ℂ] ℂ)
    (hsym : ∀ x y : V, B y x = star (B x y))
    (hpos : ∀ x : V, x ≠ 0 → 0 < (B x x).re)
    {v : V} (hv : v ≠ 0) :
    ∃ w ∈ (ℂ ∙ v : Submodule ℂ V), B w w = 1 := by
  have h := hpos v hv
  have him : (B v v).im = 0 := by
    have hz := congrArg Complex.im (hsym v v)
    change (B v v).im = -(B v v).im at hz
    linarith
  have hb : B v v = ((B v v).re : ℂ) := Complex.ext rfl (by simpa using him)
  let t := Real.sqrt (B v v).re
  have ht : t ≠ 0 := (Real.sqrt_pos.mpr h).ne'
  refine ⟨((t⁻¹ : ℝ) : ℂ) • v, Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v), ?_⟩
  have hs : (t⁻¹ : ℝ) * (t⁻¹ * (B v v).re) = 1 := by
    have ht2 : t ^ 2 = (B v v).re := Real.sq_sqrt h.le
    rw [← ht2]
    field_simp
  have hscale : B (((t⁻¹ : ℝ) : ℂ) • v) = star (((t⁻¹ : ℝ) : ℂ)) • B v :=
    map_smulₛₗ B _ _
  rw [hscale, LinearMap.smul_apply, map_smul, hb]
  change star (((t⁻¹ : ℝ) : ℂ)) * (((t⁻¹ : ℝ) : ℂ) * ((B v v).re : ℂ)) = 1
  rw [show star (((t⁻¹ : ℝ) : ℂ)) = ((t⁻¹ : ℝ) : ℂ) from Complex.conj_ofReal _]
  exact_mod_cast hs

end

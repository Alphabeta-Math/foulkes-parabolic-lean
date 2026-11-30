namespace RootPowerLeviHighestVectorsDetail

open TauCeti Representation

attribute [local instance 100] LieRing.ofAssociativeRing

private theorem lowerWeight {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ (GL (Fin (n + 2)) ℂ) V} (hρ : IsRationalRep ρ)
    {μ : Fin (n + 2) → ℤ} {x : V} (hx : x ∈ weightSpace ρ μ) :
    hρ.differential (Matrix.single 1 0 1) x ∈
      weightSpace ρ (μ + (Pi.single 1 1 - Pi.single 0 1)) := by
  have h10 : (1 : Fin (n + 2)) ≠ 0 := Fin.zero_ne_one.symm
  obtain ⟨N, A, hN, _, hA⟩ := branchingRootPolynomial hρ h10
  have hshift := apply_mem_weightSpace_of_forall_transvectionUnit_eq_sum_smul
    h10 hA hx hN
  rwa [one_nsmul, branchingRootLinearCoefficient hρ h10 hN A hA] at hshift

private theorem commuteLowering {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    (D : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ →ₗ⁅ℂ⁆ Module.End ℂ V)
    {i j : Fin (n + 2)} (hi : i ≠ 0) (hij : i < j) :
    Commute (D (Matrix.single i j 1)) (D (Matrix.single 1 0 1)) := by
  have hi' : 0 < i := Fin.pos_iff_ne_zero.mpr hi
  have hj : j ≠ 1 := by
    intro h
    subst j
    change 0 < i.val at hi'
    change i.val < 1 at hij
    omega
  let A : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ := Matrix.single i j 1
  let B : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ := Matrix.single 1 0 1
  have hbr : ⁅A, B⁆ = 0 := by
    simp [A, B, Ring.lie_def, hj, Ne.symm hi]
  have h := D.map_lie A B
  rw [hbr, map_zero, Ring.lie_def] at h
  exact sub_eq_zero.mp h.symm

private theorem weylWeight {r : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (GL (Fin r) ℂ) V) {i j : Fin r} (hij : i ≠ j)
    {μ : Fin r → ℤ} {x : V} (hx : x ∈ weightSpace ρ μ) :
    ρ (transvectionWeylElement hij) x ∈ weightSpace ρ (μ ∘ Equiv.swap i j) := by
  let g : GL (Fin r) ℂ := transvectionWeylElement hij
  rw [mem_weightSpace_iff]
  intro t
  have hconj : diagGL t * g = g * diagGL (t ∘ Equiv.swap i j) := by
    apply inv_mul_eq_iff_eq_mul.mp
    rw [← mul_assoc]
    simpa only [g, transvectionWeylElement_inv, Equiv.swap_comm j i] using
      transvectionWeylElement_mul_diagGL_mul_inv hij.symm t
  change ρ (diagGL t) (ρ g x) = _
  rw [← mul_apply_eq_comp, ← map_mul, hconj, map_mul, mul_apply_eq_comp,
    apply_of_mem_weightSpace hx, map_smul]
  rw [show (⇑(Equiv.swap i j) : Fin r → Fin r) =
    ⇑((Equiv.swap i j)⁻¹ : Equiv.Perm (Fin r)) from rfl, weightChar_comp_perm]
  rfl

private theorem rootFixes {r : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ (GL (Fin r) ℂ) V} (hρ : IsRationalRep ρ)
    {i j : Fin r} (hij : i ≠ j) {x : V}
    (hx : hρ.differential (Matrix.single i j 1) x = 0) (t : ℂ) :
    ρ (transvectionUnit hij t) x = x := by
  let _ : Module ℚ (Module.End ℂ V) := Module.compHom _ (algebraMap ℚ ℂ)
  let _ : Module ℚ V := Module.compHom V (algebraMap ℚ ℂ)
  let _ : IsScalarTower ℚ (Module.End ℂ V) V := ⟨fun _ _ _ => rfl⟩
  let D := t • hρ.differential (Matrix.single i j 1)
  obtain ⟨hn, he⟩ := branchingTransvectionExp hρ hij t
  change IsNilpotent D at hn
  change ρ (transvectionUnit hij t) = IsNilpotent.exp D at he
  have hd : D ^ 1 • x = 0 := by
    change (D ^ 1) x = 0
    simp [D, hx]
  rw [he]
  change IsNilpotent.exp D • x = x
  rw [IsNilpotent.exp_smul_eq_sum hd hn]
  simp

private theorem signedFirstRoot {n : ℕ}
    (g : GL (Fin (n + 2)) ℂ)
    (hg : (g : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ) =
      1 - Matrix.single 0 0 1 - Matrix.single 1 1 1 +
        Matrix.single 1 0 1 - Matrix.single 0 1 1)
    {j : Fin (n + 2)} (hj0 : j ≠ 0) (hj1 : j ≠ 1) (t : ℂ) :
    transvectionUnit hj0.symm t * g = g * transvectionUnit hj1.symm (-t) := by
  have h01 : (0 : Fin (n + 2)) ≠ 1 := Fin.zero_ne_one
  have hleft : Matrix.single (0 : Fin (n + 2)) j t * (g : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ) =
      Matrix.single 0 j t := by
    simp [hg, mul_sub, mul_add, hj0, hj1]
  have hright : (g : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ) * Matrix.single 1 j (-t) =
      Matrix.single 0 j t := by
    simp [hg, sub_mul, add_mul, h01, Matrix.single_neg]
  apply Units.ext
  simp only [Units.val_mul, coe_transvectionUnit_eq_one_add_single, add_mul, mul_add,
    one_mul, mul_one, hleft, hright]

private theorem weylHighest {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ (GL (Fin (n + 2)) ℂ) V} (hρ : IsRationalRep ρ)
    {x : V} (hx : ∀ i j : Fin (n + 2), i ≠ 0 → i < j →
      hρ.differential (Matrix.single i j 1) x = 0) :
    let g : GL (Fin (n + 2)) ℂ := transvectionWeylElement Fin.zero_ne_one.symm
    ((g : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ) =
      1 - Matrix.single 0 0 1 - Matrix.single 1 1 1 +
        Matrix.single 1 0 1 - Matrix.single 0 1 1) →
    ∀ i j : Fin (n + 2), i ≠ 1 → j ≠ 1 → i < j →
      hρ.differential (Matrix.single i j 1) (ρ g x) = 0 := by
  intro g hg i j hi hj hij
  apply hρ.differential_single_apply_eq_zero hij.ne
  intro t
  have hj0 : j ≠ 0 := Fin.pos_iff_ne_zero.mp ((Fin.zero_le i).trans_lt hij)
  rw [← mul_apply_eq_comp, ← map_mul]
  by_cases hi0 : i = 0
  · subst i
    have hjpos : (1 : Fin (n + 2)) < j := by
      have hj' := Fin.pos_iff_ne_zero.mpr hj0
      have hle : (1 : Fin (n + 2)) ≤ j := hj'
      exact lt_of_le_of_ne hle hj.symm
    rw [signedFirstRoot g hg hj0 hj t, map_mul, mul_apply_eq_comp,
      rootFixes hρ hj.symm (hx 1 j Fin.zero_ne_one.symm hjpos) (-t)]
  · have hcomm : Commute (transvectionUnit hij.ne t) g :=
      commute_transvectionUnit_transvectionWeylElement Fin.zero_ne_one.symm hij.ne
        (Ne.symm hi0) hj hi.symm hj0 t
    rw [hcomm.eq, map_mul, mul_apply_eq_comp, rootFixes hρ hij.ne (hx i j hi0 hij) t]

end RootPowerLeviHighestVectorsDetail

import TauCeti.RepresentationTheory.ClassicalGroups.Differential.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Transvection
import TauCeti.RepresentationTheory.ClassicalGroups.Weight.Differential
import TauCeti.RepresentationTheory.ClassicalGroups.Branching.Canonical
import TauCeti.RepresentationTheory.ClassicalGroups.Branching.ContravariantForm
import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.ContravariantForm
import TauCeti.RepresentationTheory.ClassicalGroups.GelfandTsetlin.Basis
import TauCeti.Algebra.Lie.Sl2.Classification
import TauCeti.Algebra.Lie.Sl2.CompleteReducibility
import FoulkesBranching.InitialLeviHighestLine

section
open TauCeti Representation Finset
attribute [local instance 100] LieRing.ofAssociativeRing

private theorem admissibleRootFixed {r : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ (GL (Fin r) ℂ) V} (hρ : IsRationalRep ρ)
    {i j : Fin r} (hij : i ≠ j) (x : V) :
    hρ.differential (Matrix.single i j 1) x = 0 ↔
      ∀ t : ℂ, ρ (transvectionUnit hij t) x = x := by
  refine ⟨fun hx t => ?_, hρ.differential_single_apply_eq_zero hij⟩
  letI : Module ℚ (Module.End ℂ V) := Module.compHom _ (algebraMap ℚ ℂ)
  letI : Module ℚ V := Module.compHom _ (algebraMap ℚ ℂ)
  letI : IsScalarTower ℚ (Module.End ℂ V) V := ⟨fun _ _ _ => rfl⟩
  let D := t • hρ.differential (Matrix.single i j 1)
  obtain ⟨hn, he⟩ := branchingTransvectionExp hρ hij t
  change IsNilpotent D at hn
  change ρ (transvectionUnit hij t) = IsNilpotent.exp D at he
  have hd : D ^ 1 • x = 0 := by
    change (D ^ 1) x = 0
    rw [pow_one]
    simp [D, hx]
  rw [he]
  change IsNilpotent.exp D • x = x
  rw [IsNilpotent.exp_smul_eq_sum hd hn]
  simp

private theorem admissibleActInv {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (g : G) (x : V) :
    ρ g⁻¹ (ρ g x) = x := by
  rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one]
  rfl

-- Every weight has the total of the top row. The central scalar action is determined
-- by its value on the given nonzero top vector, using irreducibility.
private theorem admissibleWeightTotal {r : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ (GL (Fin r) ℂ) V} [ρ.IsIrreducible]
    {γ l : Fin r → ℤ} {v x : V}
    (hv0 : v ≠ 0) (hv : v ∈ weightSpace ρ γ)
    (hx0 : x ≠ 0) (hx : x ∈ weightSpace ρ l) :
    (∑ i, l i) = ∑ i, γ i := by
  have hs (z : ℂˣ) :
      (z ^ (∑ i, l i) : ℂˣ) = z ^ (∑ i, γ i) := by
    let a : ℂ := ((z ^ (∑ i, γ i) : ℂˣ) : ℂ)
    let f : Module.End ℂ V := ρ (Matrix.GeneralLinearGroup.scalar (Fin r) z) - a • LinearMap.id
    have hf : ∀ g y, f (ρ g y) = ρ g (f y) := by
      intro g y
      have hc := congrArg (fun g' ↦ ρ g' y) (Matrix.GeneralLinearGroup.scalar_commute z g)
      simpa [f, map_mul, mul_apply_eq_comp] using hc
    let F := f.intertwiningMap_of_isIntertwiningMap ρ ρ hf
    have hvf : F v = 0 := by
      simpa [F, f, a] using sub_eq_zero.mpr (apply_scalar_of_mem_weightSpace hv z)
    have hF : F = 0 := (Representation.IsIrreducible.injective_or_eq_zero F).resolve_left
      fun hinj => hv0 (hinj (hvf.trans (map_zero F).symm))
    have he : ρ (Matrix.GeneralLinearGroup.scalar (Fin r) z) x = a • x := by
      simpa [F, f, sub_eq_zero] using DFunLike.congr_fun hF x
    rw [apply_scalar_of_mem_weightSpace hx z] at he
    exact Units.ext ((smul_left_injective ℂ hx0) he)
  have hchar : weightChar ℂ (fun _ : Fin 1 => ∑ i, l i) =
      weightChar ℂ (fun _ : Fin 1 => ∑ i, γ i) := by
    ext t
    simpa only [weightChar_apply, torusCharacter_def, Fin.prod_univ_one] using
      congrArg (fun u : ℂˣ => (u : ℂ)) (hs (t 0))
  exact congrFun (weightChar_injective hchar) (0 : Fin 1)

-- Diagonal eigenvalues on the retained coordinates specify every nonzero torus
-- component there. Subtracting their sum from the total specifies coordinate zero.
private theorem admissibleSourceWeight {r : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ (GL (Fin (r + 1)) ℂ) V} [ρ.IsIrreducible]
    (hρ : IsRationalRep ρ) {γ : Fin (r + 1) → ℤ} {v : V}
    (hv0 : v ≠ 0) (hv : v ∈ weightSpace ρ γ)
    (μ : Fin r → ℤ) (x : V)
    (hx : ∀ i : Fin r,
      hρ.differential (Matrix.single i.succ i.succ 1) x = (μ i : ℂ) • x) :
    x ∈ weightSpace ρ (Fin.cons ((∑ i, γ i) - ∑ i, μ i) μ) := by
  classical
  let M (l : Fin (r + 1) → ℤ) := weightSpace ρ l
  letI : DirectSum.Decomposition M := hρ.isInternal_weightSpace.chooseDecomposition
  let e := DirectSum.decomposeLinearEquiv M
  let ν := Fin.cons ((∑ i, γ i) - ∑ i, μ i) μ
  let proj (l : Fin (r + 1) → ℤ) : V →ₗ[ℂ] M l :=
    (DFinsupp.lapply l).comp e.toLinearMap
  have hcomponent (l : Fin (r + 1) → ℤ) (i : Fin r) :
      (l i.succ : ℂ) • proj l x = (μ i : ℂ) • proj l x := by
    let D := hρ.differential (Matrix.single i.succ i.succ 1)
    have hcomm : (proj l).comp D = (l i.succ : ℂ) • proj l := by
      apply DirectSum.decompose_lhom_ext M
      intro u
      ext y : 1
      have hD : D y = (u i.succ : ℂ) • (y : V) :=
        hρ.differential_single_self_apply_of_mem_weightSpace y.property i.succ
      change proj l (D y) = (l i.succ : ℂ) • proj l y
      rw [hD, map_smul]
      by_cases hu : u = l
      · subst u
        rfl
      · have hz : proj l y = 0 := by
          change e y l = 0
          simp [e, DirectSum.decomposeLinearEquiv_apply, DirectSum.decompose_coe,
            DirectSum.of_apply, hu, Ne.symm hu]
        rw [hz, smul_zero, smul_zero]
    have h := LinearMap.congr_fun hcomm x
    change proj l (D x) = (l i.succ : ℂ) • proj l x at h
    rw [show D x = (μ i : ℂ) • x from hx i, map_smul] at h
    exact h.symm
  have hz (l : Fin (r + 1) → ℤ) (hl : l ≠ ν) : proj l x = 0 := by
    by_contra hn
    have htail (i : Fin r) : l i.succ = μ i :=
      Int.cast_injective ((smul_left_injective ℂ hn) (hcomponent l i))
    have htotal := admissibleWeightTotal hv0 hv
      (show (proj l x : V) ≠ 0 from fun h => hn (Subtype.ext h)) (proj l x).property
    rw [Fin.sum_univ_succ, Finset.sum_congr rfl fun i _ => htail i] at htotal
    apply hl
    funext i
    cases i using Fin.cases with
    | zero =>
      change l 0 = (∑ i, γ i) - ∑ i, μ i
      omega
    | succ i => exact htail i
  have he : e x = DirectSum.lof ℂ _ M ν (proj ν x) := by
    ext l
    change proj l x = DirectSum.lof ℂ _ M ν (proj ν x) l
    by_cases hl : l = ν
    · subst l
      simp [DirectSum.lof_eq_of]
    · rw [hz l hl]
      simp [DirectSum.lof_eq_of, DirectSum.of_apply, hl, Ne.symm hl]
  have he' := congrArg e.symm he
  rw [LinearEquiv.symm_apply_apply] at he'
  change x = (DirectSum.decomposeLinearEquiv M).symm
    (DirectSum.lof ℂ _ M ν (proj ν x)) at he'
  rw [DirectSum.decomposeLinearEquiv_symm_lof] at he'
  exact he'.symm ▸ (proj ν x).property

end

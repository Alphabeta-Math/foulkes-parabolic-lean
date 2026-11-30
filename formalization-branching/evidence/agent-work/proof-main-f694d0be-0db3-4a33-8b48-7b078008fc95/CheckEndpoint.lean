import Mathlib.LinearAlgebra.UnitaryGroup
import TauCeti.RepresentationTheory.ClassicalGroups.Differential.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Transvection
import TauCeti.RepresentationTheory.ClassicalGroups.Weight.Differential
import TauCeti.RepresentationTheory.ClassicalGroups.Branching.Canonical
import TauCeti.RepresentationTheory.ClassicalGroups.Branching.ContravariantForm
import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.ContravariantForm
import TauCeti.RepresentationTheory.ClassicalGroups.GelfandTsetlin.Basis
import TauCeti.Algebra.Lie.Sl2.Classification
import TauCeti.Algebra.Lie.Sl2.CompleteReducibility

set_option maxHeartbeats 2000000

section

open TauCeti WithConv
attribute [local instance 100] LieRing.ofAssociativeRing

local notation "RootAlgebra" => AdditiveGroup.coordinateHopfAlgebra ℂ

private noncomputable def branchingRootDerivative (q : RootAlgebra) : ℂ :=
  Bialgebra.CounitAlgebra.algEquivSelf ℂ RootAlgebra ℂ
    ((AdditiveGroup.gaTangentLinearEquiv (R := ℂ) (B := ℂ)).symm 1 q)

private noncomputable def branchingRootCoefficient
    {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ (Matrix.GeneralLinearGroup (Fin n) ℂ) V}
    (hρ : IsRationalRep ρ) {i j : Fin n} (hij : i ≠ j) (φ : Module.Dual ℂ V) (x : V) :
    RootAlgebra :=
  letI := hρ.comodule
  (GeneralLinear.rootSubgroupCoordinateMap (R := ℂ) (N := n) hij).hom
    (Comodule.matrixCoefficient (C := GeneralLinear.coordinateHopfAlgebra ℂ n) φ x)

private theorem branchingRootCoefficient_eval
    {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ (Matrix.GeneralLinearGroup (Fin n) ℂ) V}
    (hρ : IsRationalRep ρ) {i j : Fin n} (hij : i ≠ j) (φ : Module.Dual ℂ V) (x : V)
    (g : RootAlgebra →ₐ[ℂ] ℂ) :
    g (branchingRootCoefficient hρ hij φ x) =
      φ (ρ (transvectionUnit hij (g (SymmetricAlgebra.ι ℂ ℂ 1))) x) := by
  let _ := hρ.comodule
  let f := (GeneralLinear.rootSubgroupCoordinateMap (R := ℂ) (N := n) hij).hom
  change (BialgHom.mapDomain f (toConv g)).ofConv
      (Comodule.matrixCoefficient (C := GeneralLinear.coordinateHopfAlgebra ℂ n) φ x) = _
  rw [Comodule.apply_matrixCoefficient, hρ.basePointsRepresentation_comodule_eq_pointsMulEquiv,
    GeneralLinear.mapDomain_rootSubgroupCoordinateMap, GeneralLinear.pointsMulEquiv_rootSubgroupPoints,
    AdditiveGroup.toAdd_gaPointsMulEquiv]

private theorem branchingRootCoefficient_derivative
    {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ (Matrix.GeneralLinearGroup (Fin n) ℂ) V}
    (hρ : IsRationalRep ρ) {i j : Fin n} (hij : i ≠ j) (φ : Module.Dual ℂ V) (x : V) :
    branchingRootDerivative (branchingRootCoefficient hρ hij φ x) =
      φ (hρ.differential (Matrix.single i j 1) x) := by
  let _ := hρ.comodule
  let f := (GeneralLinear.rootSubgroupCoordinateMap (R := ℂ) (N := n) hij).hom
  let d := (AdditiveGroup.gaTangentLinearEquiv (R := ℂ) (B := ℂ)).symm 1
  have ht : (GeneralLinear.tangentLieEquivMatrix (R := ℂ) (B := ℂ) n).symm
        (Matrix.single i j 1) = derivationComp f d := by
    rw [LieEquiv.symm_apply_eq, GeneralLinear.tangentLieEquivMatrix_apply]
    change Matrix.single i j 1 = GeneralLinear.tangentMatrix n
      (derivationComp (GeneralLinear.rootSubgroupCoordinateMap (R := ℂ) (N := n) hij).hom d)
    rw [GeneralLinear.tangentMatrix_derivationComp_rootSubgroup]
    simp only [d, LinearEquiv.apply_symm_apply]
  rw [hρ.differential_apply, ht]
  exact (algEquivSelf_derivationComp_apply f d
    (Comodule.matrixCoefficient (C := GeneralLinear.coordinateHopfAlgebra ℂ n) φ x)).symm.trans
    (Derivation.apply_matrixCoefficient (derivationComp f d) φ x)

private theorem branchingWeylTransvection
    {n : ℕ} {i j : Fin n} (hij : i ≠ j) (t : ℂ) :
    transvectionWeylElement hij * transvectionUnit hij t =
      transvectionUnit hij.symm (-t) * transvectionWeylElement hij := by
  let g : Matrix.GeneralLinearGroup (Fin n) ℂ := transvectionWeylElement hij
  have hginv : g⁻¹ = transvectionWeylElement hij.symm := transvectionWeylElement_inv hij
  have h := transvectionWeylElement_mul_transvectionUnit_mul_inv_self hij t
  change g * transvectionUnit hij t * transvectionWeylElement hij.symm = _ at h
  rw [← hginv] at h
  change g * transvectionUnit hij t = _
  calc
    g * transvectionUnit hij t = (g * transvectionUnit hij t * g⁻¹) * g := by
      simp only [mul_assoc, inv_mul_cancel, mul_one]
    _ = transvectionUnit hij.symm (-t) * g := by rw [h]

private theorem branchingWeylDifferential
    {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ (Matrix.GeneralLinearGroup (Fin n) ℂ) V}
    (hρ : IsRationalRep ρ) {i j : Fin n} (hij : i ≠ j) :
    ρ (transvectionWeylElement hij) * hρ.differential (Matrix.single i j 1) =
      -hρ.differential (Matrix.single j i 1) * ρ (transvectionWeylElement hij) := by
  let W := ρ (transvectionWeylElement hij)
  -- Page 4, the unnumbered transfer following (6). Differentiate the checked
  -- Weyl conjugation on root subgroups at the additive identity. Complex points
  -- determine a restricted matrix coefficient in the reduced root coordinate
  -- algebra. Its tangent derivative gives the root operator for the actual
  -- rational action, so the transfer needs only the linear term of the root word.
  apply LinearMap.ext
  intro x
  have hφ (φ : Module.Dual ℂ V) :
      φ (W (hρ.differential (Matrix.single i j 1) x)) =
        -φ (hρ.differential (Matrix.single j i 1) (W x)) := by
    let q := branchingRootCoefficient hρ hij.symm φ (W x)
    have heq : branchingRootCoefficient hρ hij (φ.comp W) x =
        HopfAlgebra.antipodeAlgHom ℂ RootAlgebra q := by
      apply TauCeti.eq_of_forall_algHom_apply_eq (k := ℂ) (A := RootAlgebra) (K := ℂ)
      intro g
      let gneg := g.comp (HopfAlgebra.antipodeAlgHom ℂ RootAlgebra)
      change g (branchingRootCoefficient hρ hij (φ.comp W) x) =
        gneg (branchingRootCoefficient hρ hij.symm φ (W x))
      rw [branchingRootCoefficient_eval, branchingRootCoefficient_eval]
      have hneg : gneg (SymmetricAlgebra.ι ℂ ℂ 1) = -g (SymmetricAlgebra.ι ℂ ℂ 1) := by
        change g ((HopfAlgebra.antipodeAlgHom ℂ RootAlgebra) (SymmetricAlgebra.ι ℂ ℂ 1)) = _
        rw [HopfAlgebra.antipodeAlgHom_apply, SymmetricAlgebra.antipode_ι, map_neg]
      rw [hneg]
      have h := congrArg (fun u => ρ u) (branchingWeylTransvection hij (g (SymmetricAlgebra.ι ℂ ℂ 1)))
      simp only [map_mul] at h
      exact congrArg φ (LinearMap.congr_fun h x)
    have ht := congrArg branchingRootDerivative heq
    rw [branchingRootCoefficient_derivative] at ht
    have hneg : branchingRootDerivative (HopfAlgebra.antipodeAlgHom ℂ RootAlgebra q) =
        -branchingRootDerivative q := by
      simp only [branchingRootDerivative, HopfAlgebra.antipodeAlgHom_apply,
        Derivation.apply_antipode, map_neg]
    rw [hneg] at ht
    change _ = -branchingRootDerivative (branchingRootCoefficient hρ hij.symm φ (W x)) at ht
    rw [branchingRootCoefficient_derivative] at ht
    exact ht
  change W (hρ.differential (Matrix.single i j 1) x) =
      (-hρ.differential (Matrix.single j i 1)) (W x)
  by_contra h
  obtain ⟨φ, hne⟩ := Module.Projective.exists_dual_ne_zero ℂ (sub_ne_zero.mpr h)
  apply hne
  rw [map_sub, LinearMap.neg_apply, map_neg, hφ, sub_self]

end


theorem WeylRootPowerOverlapTransfer : (∀ (n : Nat) (γ : Fin (n + 2) → Int),
  Antitone γ →
  (∀ i : Fin (n + 2), 0 ≤ γ i) →
  ∀ (V : Type*) [AddCommGroup V] [Module Complex V] [Module.Finite Complex V]
    (ρ : Representation Complex (Matrix.GeneralLinearGroup (Fin (n + 2)) Complex) V)
    (hpoly : TauCeti.IsPolynomialRep ρ),
    Representation.IsIrreducible ρ →
    (∃ v : V, v ≠ 0 ∧ v ∈ TauCeti.weightSpace ρ γ ∧
      ∀ (i j : Fin (n + 2)) (hij : i < j) (z : Complex),
        ρ (TauCeti.transvectionUnit (ne_of_lt hij) z) v = v) →
    ∀ (B : LinearMap (starRingEnd Complex) V (Module.Dual Complex V)),
      (∀ x y : V, B y x = star (B x y)) →
      (∀ x : V, x ≠ 0 → 0 < Complex.re (B x x)) →
      (∀ (u : Matrix.unitaryGroup (Fin (n + 2)) Complex) (x y : V),
        B (ρ (Unitary.toUnits u) x) (ρ (Unitary.toUnits u) y) = B x y) →
      let dE : Fin (n + 2) → Fin (n + 2) → Module.End Complex V :=
        fun i j => TauCeti.IsRationalRep.differential
          (TauCeti.IsPolynomialRep.isRationalRep hpoly) (Matrix.single i j 1)
      (∀ (i j : Fin (n + 2)) (x y : V), B (dE i j x) y = B x (dE j i y)) →
      let F := dE 1 0
      let E := dE 0 1
      let _H := dE 0 0 - dE 1 1
      let W := ρ (TauCeti.transvectionWeylElement
        (show (1 : Fin (n + 2)) ≠ 0 from Ne.symm Fin.zero_ne_one))
      ∀ (c : Fin n → Int),
        (∀ j : Fin n, γ (Fin.castSucc (Fin.succ j)) ≥ c j ∧
          c j ≥ γ (Fin.succ (Fin.succ j))) →
        let p := γ 0 - γ 1
        let s : Fin n → Int := fun j => c j - γ (Fin.succ (Fin.succ j))
        let S := Finset.sum Finset.univ s
        let k := p - S
        let bTail : Fin n → Int := fun j => γ 1 - c j + (Int.ofNat j.val + 2)
        let _aTail : Fin n → Int := fun j => bTail j + s j
        0 ≤ k →
        let μ : Fin (n + 2) → Int := Fin.cons (γ 0 - S) (Fin.cons (γ 1) c)
        ∀ (w : V),
          B w w = 1 →
          w ∈ TauCeti.weightSpace ρ μ →
          (∀ i j : Fin (n + 2), i ≠ 0 → i < j → dE i j w = 0) →
          ∀ (b d : Nat),
            Int.ofNat b + Int.ofNat d ≤ k →
            let _h := k - Int.ofNat b - Int.ofNat d
            let _v_b := (F ^ b) w
            let z_d := (W * F ^ d) w
            W * F ^ d = (-E) ^ d * W ∧
              B z_d ((F ^ Int.toNat (k - Int.ofNat d)) w) =
                (-1 : Complex) ^ d * B (W w) ((F ^ Int.toNat k) w)) :=
(by
  intro n γ hγ hγnonneg V _ _ _ ρ hpoly hirred hhighest B hsym hpos hu dE hadj
    F E H W c hc p s S k bTail aTail hk μ w hw hweight hlevi b d hbd h vb zd
  have hroot : W * F = (-E) * W :=
    branchingWeylDifferential (TauCeti.IsPolynomialRep.isRationalRep hpoly)
      (show (1 : Fin (n + 2)) ≠ 0 from Ne.symm Fin.zero_ne_one)
  -- Page 4, after (6). Iterate conjugation in the endomorphism ring.
  have hpower (r : ℕ) : W * F ^ r = (-E) ^ r * W := by
    induction r with
    | zero => simp
    | succ r ih => rw [pow_succ, ← mul_assoc, ih, mul_assoc, hroot, ← mul_assoc, ← pow_succ]
  refine ⟨hpower d, ?_⟩
  -- Move each -E across the form using the assumed adjoint of E.
  -- Negation has the same sign in the conjugate-linear first slot.
  have hmove (r : ℕ) (x y : V) : B (((-E) ^ r) x) y =
      (-1 : ℂ) ^ r * B x ((F ^ r) y) := by
    induction r generalizing x y with
    | zero => simp
    | succ r ih =>
      rw [pow_succ, mul_apply_eq_comp, ih, LinearMap.neg_apply, map_neg, LinearMap.neg_apply,
        hadj 0 1, ← mul_apply_eq_comp, ← pow_succ', pow_succ]
      ring
  -- The exponent k-d is nonnegative by the article’s bound b+d ≤ k.
  change (b : ℤ) + (d : ℤ) ≤ k at hbd
  have hindex : d + (k - (d : ℤ)).toNat = k.toNat := by
    omega
  change B ((W * F ^ d) w) ((F ^ (k - (d : ℤ)).toNat) w) = _
  rw [hpower, mul_apply_eq_comp, hmove, ← mul_apply_eq_comp, ← pow_add, hindex]
)

#print axioms WeylRootPowerOverlapTransfer

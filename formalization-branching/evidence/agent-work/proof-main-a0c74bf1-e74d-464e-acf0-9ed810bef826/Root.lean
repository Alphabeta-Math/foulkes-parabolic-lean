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

import FoulkesBranching.WeylRootPowerOverlapTransfer
import Mathlib.RingTheory.Nilpotent.Exp

set_option maxHeartbeats 2000000

section

open TauCeti WithConv
attribute [local instance 100] LieRing.ofAssociativeRing

local notation "RootAlgebra" => AdditiveGroup.coordinateHopfAlgebra ℂ

private noncomputable def initialRootDerivative (q : RootAlgebra) : ℂ :=
  Bialgebra.CounitAlgebra.algEquivSelf ℂ RootAlgebra ℂ
    ((AdditiveGroup.gaTangentLinearEquiv (R := ℂ) (B := ℂ)).symm 1 q)

private noncomputable def initialRootCoefficient
    {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ (Matrix.GeneralLinearGroup (Fin n) ℂ) V}
    (hρ : IsRationalRep ρ) {i j : Fin n} (hij : i ≠ j) (φ : Module.Dual ℂ V) (x : V) :
    RootAlgebra :=
  letI := hρ.comodule
  (GeneralLinear.rootSubgroupCoordinateMap (R := ℂ) (N := n) hij).hom
    (Comodule.matrixCoefficient (C := GeneralLinear.coordinateHopfAlgebra ℂ n) φ x)

private theorem initialRootCoefficient_eval
    {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ (Matrix.GeneralLinearGroup (Fin n) ℂ) V}
    (hρ : IsRationalRep ρ) {i j : Fin n} (hij : i ≠ j) (φ : Module.Dual ℂ V) (x : V)
    (g : RootAlgebra →ₐ[ℂ] ℂ) :
    g (initialRootCoefficient hρ hij φ x) =
      φ (ρ (transvectionUnit hij (g (SymmetricAlgebra.ι ℂ ℂ 1))) x) := by
  let _ := hρ.comodule
  let f := (GeneralLinear.rootSubgroupCoordinateMap (R := ℂ) (N := n) hij).hom
  change (BialgHom.mapDomain f (toConv g)).ofConv
      (Comodule.matrixCoefficient (C := GeneralLinear.coordinateHopfAlgebra ℂ n) φ x) = _
  rw [Comodule.apply_matrixCoefficient, hρ.basePointsRepresentation_comodule_eq_pointsMulEquiv,
    GeneralLinear.mapDomain_rootSubgroupCoordinateMap, GeneralLinear.pointsMulEquiv_rootSubgroupPoints,
    AdditiveGroup.toAdd_gaPointsMulEquiv]

private theorem initialRootCoefficient_derivative
    {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ (Matrix.GeneralLinearGroup (Fin n) ℂ) V}
    (hρ : IsRationalRep ρ) {i j : Fin n} (hij : i ≠ j) (φ : Module.Dual ℂ V) (x : V) :
    initialRootDerivative (initialRootCoefficient hρ hij φ x) =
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

open Finset Polynomial

/-- A root subgroup acts by a finite polynomial, padded through degree one. -/
theorem branchingRootPolynomial {r : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ (GL (Fin r) ℂ) V} (hρ : IsRationalRep ρ)
    {i j : Fin r} (hij : i ≠ j) :
    ∃ (N : ℕ) (A : ℕ → Module.End ℂ V),
      1 < N ∧ (∀ a ≥ N, A a = 0) ∧
      (∀ t : ℂ, ρ (transvectionUnit hij t) = ∑ a ∈ range N, t ^ a • A a) := by
  obtain ⟨d, Q, hQ⟩ := hρ.exists_forall_transvectionUnit_eq_sum_smul hij
  let A := fun a => if a < d then Q a else 0
  refine ⟨d + 2, A, by omega, fun a ha => ite_eq_right (by omega), fun t => ?_⟩
  rw [hQ, sum_range_succ, sum_range_succ]
  simp only [A, lt_irrefl, ite_false, smul_zero, add_zero]
  rw [ite_eq_right (by omega : ¬d + 1 < d), smul_zero, add_zero]
  exact sum_congr rfl fun a ha => by rw [ite_eq_left (mem_range.mp ha)]

/-- The linear coefficient is the actual differential at the matrix unit. -/
theorem branchingRootLinearCoefficient {r : ℕ}
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ (GL (Fin r) ℂ) V} (hρ : IsRationalRep ρ)
    {i j : Fin r} (hij : i ≠ j) {N : ℕ} (hN : 1 < N)
    (A : ℕ → Module.End ℂ V)
    (hA : ∀ t : ℂ, ρ (transvectionUnit hij t) = ∑ a ∈ range N, t ^ a • A a) :
    A 1 = hρ.differential (Matrix.single i j 1) := by
  apply LinearMap.ext
  intro x
  by_contra hne
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_ne_zero ℂ (sub_ne_zero.mpr hne)
  let X : RootAlgebra := SymmetricAlgebra.ι ℂ ℂ 1
  have heq : initialRootCoefficient hρ hij φ x =
      ∑ a ∈ range N, φ (A a x) • X ^ a := by
    apply TauCeti.eq_of_forall_algHom_apply_eq (k := ℂ) (A := RootAlgebra) (K := ℂ)
    intro g
    rw [initialRootCoefficient_eval, hA (g X)]
    simp only [map_sum, LinearMap.sum_apply, LinearMap.smul_apply, map_smul, map_pow, X]
    simp only [smul_eq_mul, mul_comm]
  let d := (AdditiveGroup.gaTangentLinearEquiv (R := ℂ) (B := ℂ)).symm 1
  let f := (Bialgebra.CounitAlgebra.algEquivSelf ℂ RootAlgebra ℂ).toLinearMap.comp
    d.toLinearMap
  have hd (a : ℕ) (ha : a ≠ 1) : f (X ^ a) = 0 := by
    change Bialgebra.CounitAlgebra.algEquivSelf ℂ RootAlgebra ℂ (d (X ^ a)) = 0
    rw [AdditiveGroup.tangent_ι_pow_eq_zero d 1 ha, map_zero]
  have h1 : f X = 1 := by
    change AdditiveGroup.gaTangentLinearEquiv d = (1 : ℂ)
    exact LinearEquiv.apply_symm_apply _ _
  have h := congrArg f heq
  change initialRootDerivative (initialRootCoefficient hρ hij φ x) = _ at h
  rw [initialRootCoefficient_derivative, map_sum, sum_eq_single 1] at h
  · apply hφ
    rw [map_smul, pow_one, h1, smul_eq_mul, mul_one] at h
    exact (map_sub φ _ _).trans (sub_eq_zero.mpr h.symm)
  · intro a _ ha
    rw [map_smul, hd a ha, smul_zero]
  · exact fun h => False.elim (h (mem_range.mpr hN))

private noncomputable def initialScalarPolynomial
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (N : ℕ) (A : ℕ → Module.End ℂ V) (φ : Module.Dual ℂ V) (x : V) : ℂ[X] :=
  ∑ a ∈ range N, monomial a (φ (A a x))

private theorem initialScalarPolynomial_coeff
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    {N : ℕ} {A : ℕ → Module.End ℂ V} (hzero : ∀ a ≥ N, A a = 0)
    (φ : Module.Dual ℂ V) (x : V) (a : ℕ) :
    (initialScalarPolynomial N A φ x).coeff a = φ (A a x) := by
  classical
  simp only [initialScalarPolynomial, finsetSum_coeff, coeff_monomial_apply]
  rw [sum_eq_single a]
  · rw [ite_eq_left rfl]
  · intro b _ hb
    rw [ite_eq_right hb]
  · intro ha
    rw [ite_eq_left rfl, hzero a (Nat.le_of_not_gt (fun h => ha (mem_range.mpr h))),
      LinearMap.zero_apply, map_zero]

private theorem initialScalarPolynomial_eval
    {r : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ (GL (Fin r) ℂ) V} {i j : Fin r} {hij : i ≠ j}
    {N : ℕ} {A : ℕ → Module.End ℂ V}
    (hA : ∀ t : ℂ, ρ (transvectionUnit hij t) = ∑ a ∈ range N, t ^ a • A a)
    (φ : Module.Dual ℂ V) (x : V) (t : ℂ) :
    (initialScalarPolynomial N A φ x).eval t = φ (ρ (transvectionUnit hij t) x) := by
  rw [hA]
  simp only [initialScalarPolynomial, eval_finsetSum, eval_monomial, LinearMap.sum_apply,
    map_sum, LinearMap.smul_apply, map_smul, smul_eq_mul, mul_comm]

private theorem initialRootRecurrence
    {r : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ (GL (Fin r) ℂ) V} {i j : Fin r} {hij : i ≠ j}
    {N : ℕ} {A : ℕ → Module.End ℂ V} (hzero : ∀ a ≥ N, A a = 0)
    (hA : ∀ t : ℂ, ρ (transvectionUnit hij t) = ∑ a ∈ range N, t ^ a • A a) (a : ℕ) :
    ((a + 1 : ℕ) : ℂ) • A (a + 1) = A a * A 1 := by
  apply LinearMap.ext
  intro x
  by_contra hne
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_ne_zero ℂ (sub_ne_zero.mpr hne)
  let P := initialScalarPolynomial N A φ x
  have hd : P.derivative = initialScalarPolynomial N A φ (A 1 x) := by
    apply Polynomial.funext
    intro t
    let ψ := φ.comp (ρ (transvectionUnit hij t))
    have hshift : P.comp (Polynomial.X + C t) = initialScalarPolynomial N A ψ x := by
      apply Polynomial.funext
      intro u
      simp only [eval_comp, eval_add, eval_X, eval_C, P, initialScalarPolynomial_eval hA]
      rw [add_comm u t, transvectionUnit_add, map_mul]
      rfl
    have hh := congrArg (fun p : ℂ[X] => p.derivative.eval 0) hshift
    have hl : (P.comp (Polynomial.X + C t)).derivative.eval 0 = P.derivative.eval t := by
      simp [derivative_comp, eval_comp]
    change (P.comp (Polynomial.X + C t)).derivative.eval 0 = _ at hh
    rw [hl, ← coeff_zero_eq_eval_zero, coeff_derivative] at hh
    simpa only [zero_add, Nat.cast_zero, Nat.cast_one, mul_one,
      initialScalarPolynomial_coeff hzero, ψ, LinearMap.comp_apply,
      initialScalarPolynomial_eval hA] using hh
  have hh := congrArg (fun p : ℂ[X] => p.coeff a) hd
  simp only [P, coeff_derivative, initialScalarPolynomial_coeff hzero] at hh
  apply hφ
  simp only [map_sub, LinearMap.smul_apply, map_smul, smul_eq_mul, mul_apply_eq_comp, Nat.cast_add, Nat.cast_one,
    mul_comm _ (φ (A (a + 1) x)), hh, sub_self]

/-- The transvection acts by the finite rational exponential of its root operator. -/
theorem branchingTransvectionExp {r : ℕ}
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ (GL (Fin r) ℂ) V} (hρ : IsRationalRep ρ)
    {i j : Fin r} (hij : i ≠ j) (t : ℂ) :
    letI : Module ℚ (Module.End ℂ V) := Module.compHom _ (algebraMap ℚ ℂ)
    IsNilpotent (t • hρ.differential (Matrix.single i j 1)) ∧
      ρ (transvectionUnit hij t) = IsNilpotent.exp (t • hρ.differential (Matrix.single i j 1)) := by
  letI : Module ℚ (Module.End ℂ V) := Module.compHom _ (algebraMap ℚ ℂ)
  obtain ⟨N, A, hN, hzero, hA⟩ := branchingRootPolynomial hρ hij
  let D := hρ.differential (Matrix.single i j 1)
  have h1 : A 1 = D := branchingRootLinearCoefficient hρ hij hN A hA
  have h0 : A 0 = 1 := by
    have h := hA 0
    rw [transvectionUnit_zero, map_one, sum_eq_single 0] at h
    · simpa using h.symm
    · intro a _ ha
      rw [zero_pow ha, zero_smul]
    · exact fun h => False.elim (h (mem_range.mpr (by omega)))
  have hfac : ∀ a : ℕ, (a.factorial : ℂ) • A a = D ^ a := by
    intro a
    induction a with
    | zero => simpa using h0
    | succ a ha =>
      rw [Nat.factorial_succ, Nat.cast_mul, mul_smul, smul_comm,
        initialRootRecurrence hzero hA a, ← smul_mul_assoc, ha, h1, pow_succ]
  have hp : D ^ N = 0 := by rw [← hfac, hzero N le_rfl, smul_zero]
  have ht : (t • D) ^ N = 0 := by rw [_root_.smul_pow, hp, smul_zero]
  refine ⟨⟨N, ht⟩, ?_⟩
  change ρ (transvectionUnit hij t) = IsNilpotent.exp (t • D)
  rw [IsNilpotent.exp_eq_sum ht, hA]
  refine sum_congr rfl fun a _ => ?_
  change t ^ a • A a = (algebraMap ℚ ℂ (a.factorial : ℚ)⁻¹) • (t • D) ^ a
  rw [_root_.smul_pow, map_inv₀, map_natCast, ← hfac, smul_comm (t ^ a), smul_smul,
    inv_mul_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero a), one_smul]

private theorem initialRootFixes {r : ℕ}
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ (GL (Fin r) ℂ) V} (hρ : IsRationalRep ρ)
    {i j : Fin r} (hij : i ≠ j) (x : V) :
    hρ.differential (Matrix.single i j 1) x = 0 ↔
      ∀ t : ℂ, ρ (transvectionUnit hij t) x = x := by
  refine ⟨fun hx t => ?_, hρ.differential_single_apply_eq_zero hij⟩
  letI : Module ℚ (Module.End ℂ V) := Module.compHom _ (algebraMap ℚ ℂ)
  letI : Module ℚ V := Module.compHom V (algebraMap ℚ ℂ)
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

end

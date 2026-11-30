import Mathlib.RingTheory.Nilpotent.Exp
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


section
open TauCeti Finset Representation
attribute [local instance 100] LieRing.ofAssociativeRing

private theorem initialHighestLineInIrred {r : ℕ} {M : Type*}
    [AddCommGroup M] [Module ℂ M]
    {σ : Representation ℂ (GL (Fin r) ℂ) M} [σ.IsIrreducible]
    (hσ : IsRationalRep σ) {l : Fin r → ℤ} {w : M} (hw0 : w ≠ 0)
    (hw : w ∈ weightSpace σ l)
    (hrw : ∀ (i j : Fin r) (hij : i < j) (t : ℂ), σ (transvectionUnit hij.ne t) w = w)
    (μ : Fin r → ℤ) (x : M) (hx : x ∈ weightSpace σ μ)
    (hrx : ∀ (i j : Fin r) (hij : i < j) (t : ℂ), σ (transvectionUnit hij.ne t) x = x) :
    x = 0 ∨ μ = l ∧ ∃ a : ℂ, a • w = x := by
  by_cases hx0 : x = 0
  · exact Or.inl hx0
  letI := LieRingModule.compLieHom M hσ.differential
  letI := LieModule.compLieHom M hσ.differential
  letI : LieModule.IsIrreducible ℂ (Matrix (Fin r) (Fin r) ℂ) M :=
    hσ.isIrreducible_differential
  have hwt := hσ.isGlHighestWeightVector_differential hw0 hw hrw
  have hxt := hσ.isGlHighestWeightVector_differential hx0 hx hrx
  have heq := hwt.weight_eq_of_isIrreducible hxt
  have hμ : μ = l := funext fun i => Int.cast_injective (congrFun heq i)
  subst μ
  refine Or.inr ⟨rfl, ?_⟩
  apply Submodule.mem_span_singleton.mp
  rw [← weightSpace_eq_span_singleton_of_isGlHighestWeightVector_of_lieSpan_eq_top
    hwt (lieSpan_singleton_eq_top_of_ne_zero hw0)]
  exact (mem_weightSpace_glWeightEquiv_iff _ _).mpr hxt.lie_single_self_eq_smul

private theorem initialDirectSumHighestLine {r : ℕ} {V I : Type*}
    [AddCommGroup V] [Module ℂ V]
    (M : I → Type*) [∀ a, AddCommGroup (M a)] [∀ a, Module ℂ (M a)]
    {τ : Representation ℂ (GL (Fin r) ℂ) V}
    {σ : ∀ a, Representation ℂ (GL (Fin r) ℂ) (M a)}
    (f : τ.Equiv (Representation.directSum σ))
    (l : I → Fin r → ℤ) (hl : Function.Injective l)
    (u : ∀ a, M a) (hu0 : ∀ a, u a ≠ 0)
    (hu : ∀ a, u a ∈ weightSpace (σ a) (l a))
    (hur : ∀ a (i j : Fin r) (hij : i < j) (t : ℂ), σ a (transvectionUnit hij.ne t) (u a) = u a)
    (hline : ∀ a (μ : Fin r → ℤ) (x : M a), x ∈ weightSpace (σ a) μ →
      (∀ (i j : Fin r) (hij : i < j) (t : ℂ), σ a (transvectionUnit hij.ne t) x = x) →
      x = 0 ∨ μ = l a ∧ ∃ b : ℂ, b • u a = x)
    (a₀ : I) :
    ∃ w : V, w ≠ 0 ∧ ∀ x : V, x ∈ (ℂ ∙ w : Submodule ℂ V) ↔
      x ∈ weightSpace τ (l a₀) ∧
      ∀ (i j : Fin r) (hij : i < j) (t : ℂ), τ (transvectionUnit hij.ne t) x = x := by
  classical
  let w := f.symm (DFinsupp.single a₀ (u a₀))
  have hw0 : w ≠ 0 := by
    intro h
    have hz : (DFinsupp.single a₀ (u a₀) : Π₀ a : I, M a) = 0 := by
      simpa only [w, Representation.Equiv.apply_symm_apply, map_zero] using congrArg f h
    exact hu0 a₀ (by simpa using congrArg (fun b : Π₀ a : I, M a => b a₀) hz)
  have intertwine (g : GL (Fin r) ℂ) (x : V) (a : I) :
      f (τ g x) a = σ a g (f x a) := by
    have hh := LinearMap.congr_fun (f.toIntertwiningMap.isIntertwining' g) x
    change f (τ g x) = (Representation.directSum σ g) (f x) at hh
    rw [hh]
    simp [Representation.directSum]
  have hfw : f w = DFinsupp.single a₀ (u a₀) := f.apply_symm_apply _
  have hdiag (t : Fin r → ℂˣ) :
      τ (diagGL t) w = (weightChar ℂ (l a₀) t : ℂ) • w := by
    apply f.injective
    change f (τ (diagGL t) w) = f ((weightChar ℂ (l a₀) t : ℂ) • w)
    rw [map_smul]
    apply DFinsupp.ext
    intro a
    rw [intertwine, DFinsupp.smul_apply, hfw]
    by_cases ha : a = a₀
    · subst a
      simpa only [DFinsupp.single_eq_same] using apply_of_mem_weightSpace (hu a₀) t
    · rw [DFinsupp.single_eq_of_ne ha, map_zero, smul_zero]
  have hroot (i j : Fin r) (hij : i < j) (t : ℂ) :
      τ (transvectionUnit hij.ne t) w = w := by
    apply f.injective
    change f (τ (transvectionUnit hij.ne t) w) = f w
    apply DFinsupp.ext
    intro a
    rw [intertwine, hfw]
    by_cases ha : a = a₀
    · subst a
      simpa only [DFinsupp.single_eq_same] using
        hur a₀ i j hij t
    · rw [DFinsupp.single_eq_of_ne ha, map_zero]
  refine ⟨w, hw0, fun x => ⟨?_, ?_⟩⟩
  · intro hx
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hx
    exact ⟨Submodule.smul_mem _ _ ((mem_weightSpace_iff _ _ _).mpr hdiag),
      fun i j hij t => (map_smul _ _ _).trans (congrArg (b • ·) (hroot i j hij t))⟩
  · rintro ⟨hx, hxroot⟩
    have hc (a : I) :
        f x a = 0 ∨ l a₀ = l a ∧
          ∃ b : ℂ, b • u a = f x a := by
      apply hline a
      · apply (mem_weightSpace_iff _ _ _).mpr
        intro t
        have e₁ := apply_of_mem_weightSpace hx t
        change τ (diagGL t) x = _ at e₁
        rw [← intertwine, e₁, map_smul, DFinsupp.smul_apply]
      · intro i j hij t
        rw [← intertwine, hxroot i j hij t]
    have hxa (a : I) (ha : a ≠ a₀) : f x a = 0 := by
      obtain hz | ⟨heq, _⟩ := hc a
      · exact hz
      · exact (ha (hl heq.symm)).elim
    have hxμ : f x a₀ ∈ weightSpace (σ a₀) (l a₀) := by
      apply (mem_weightSpace_iff _ _ _).mpr
      intro t
      change σ a₀ (diagGL t) (f x a₀) = _
      have e₁ := apply_of_mem_weightSpace hx t
      change τ (diagGL t) x = _ at e₁
      rw [← intertwine, e₁, map_smul, DFinsupp.smul_apply]
    have hxroot' (i j : Fin r) (hij : i < j) (t : ℂ) :
        σ a₀ (transvectionUnit hij.ne t) (f x a₀) = f x a₀ := by
      change σ a₀ (transvectionUnit hij.ne t) (f x a₀) = _
      rw [← intertwine, hxroot i j hij t]
    have hex : ∃ b : ℂ, b • u a₀ = f x a₀ := by
      obtain hz | ⟨_, he⟩ := hline a₀ (l a₀) (f x a₀) hxμ hxroot'
      · exact ⟨0, (zero_smul _ _).trans hz.symm⟩
      · exact he
    obtain ⟨b, hb⟩ := hex
    refine Submodule.mem_span_singleton.mpr ⟨b, f.injective ?_⟩
    change f (b • w) = f x
    rw [map_smul, hfw]
    apply DFinsupp.ext
    intro a
    rw [DFinsupp.smul_apply]
    by_cases ha : a = a₀
    · subst a
      rw [DFinsupp.single_eq_same, hb]
    · rw [DFinsupp.single_eq_of_ne ha, hxa a ha, smul_zero]


private abbrev InitialWeylCarrier (n : ℕ) (m : YoungDiagram) : Type :=
  ↥(weylModuleOfShape ℂ n m).toSubmodule

attribute [local irreducible] TauCeti.DominantWeight.detShiftShape

-- Name the carrier instances so elaboration can use them without reducing the
-- ambient tensor power. Both are the instances of the defining submodule.
noncomputable local instance (priority := 2000) initialWeylCarrierGroup (n : ℕ) (m : YoungDiagram) :
    AddCommGroup (InitialWeylCarrier n m) :=
  Submodule.addCommGroup (weylModuleOfShape ℂ n m).toSubmodule

noncomputable local instance (priority := 2000) initialWeylCarrierMonoid (n : ℕ) (m : YoungDiagram) :
    AddCommMonoid (InitialWeylCarrier n m) :=
  Submodule.addCommMonoid (weylModuleOfShape ℂ n m).toSubmodule

noncomputable local instance (priority := 2000) initialWeylCarrierModule (n : ℕ) (m : YoungDiagram) :
    Module ℂ (InitialWeylCarrier n m) :=
  Submodule.module (weylModuleOfShape ℂ n m).toSubmodule

set_option maxSynthPendingDepth 4 in
set_option maxHeartbeats 3500000 in
private theorem initialWeylModelEquiv {r : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ (GL (Fin r) ℂ) V} [ρ.IsIrreducible]
    (hρ : IsRationalRep ρ) (l : DominantWeight r)
    {v : V} (hv0 : v ≠ 0) (hv : v ∈ weightSpace ρ l.1)
    (hr : ∀ (i j : Fin r) (hij : i < j) (t : ℂ), ρ (transvectionUnit hij.ne t) v = v) :
    Nonempty (Representation.Equiv ρ (rationalWeylRep ℂ r l)) := by
  let M := ↥(weylModuleOfShape ℂ r l.detShiftShape).toSubmodule
  let _ : AddCommGroup M := inferInstanceAs
    (AddCommGroup ↥(weylModuleOfShape ℂ r l.detShiftShape).toSubmodule)
  let σ : Representation ℂ (GL (Fin r) ℂ) M := rationalWeylRep ℂ r l
  change Nonempty (Representation.Equiv ρ σ)
  have hσ : IsRationalRep σ := isRationalRep_rationalWeylRep r l
  let _ : Representation.IsIrreducible (V := M) σ :=
    isIrreducible_rationalWeylRep ℂ r l
  have htop : weightSpace σ l.1 ≠ ⊥ := weightSpace_rationalWeylRep_self_ne_bot ℂ l
  obtain ⟨top, ht, ht0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (R := ℂ) (M := M) htop
  have hfix (i j : Fin r) (hij : i < j) (t : ℂ) : σ (transvectionUnit hij.ne t) top = top :=
    rationalWeylRep_apply_transvectionUnit_eq_self l hij ht t
  exact hρ.nonempty_equiv_of_highestWeightVector (V := M) (σ := σ) hσ hv0 hv hr ht0 ht hfix

private theorem initialWeylTopCertificate {r : ℕ} (l : DominantWeight r) :
    ∃ u : InitialWeylCarrier r l.detShiftShape, u ≠ 0 ∧
      u ∈ weightSpace (rationalWeylRep ℂ r l) l.1 ∧
      (∀ (i j : Fin r) (hij : i < j) (t : ℂ),
        rationalWeylRep ℂ r l (transvectionUnit hij.ne t) u = u) ∧
      ∀ (ν : Fin r → ℤ) (x : InitialWeylCarrier r l.detShiftShape),
        x ∈ weightSpace (rationalWeylRep ℂ r l) ν →
        (∀ (i j : Fin r) (hij : i < j) (t : ℂ),
          rationalWeylRep ℂ r l (transvectionUnit hij.ne t) x = x) →
        x = 0 ∨ ν = l.1 ∧ ∃ b : ℂ, b • u = x := by
  let M := InitialWeylCarrier r l.detShiftShape
  let σ : Representation ℂ (GL (Fin r) ℂ) M := rationalWeylRep ℂ r l
  let _ : Representation.IsIrreducible (V := M) σ := isIrreducible_rationalWeylRep ℂ r l
  have ht : weightSpace σ l.1 ≠ ⊥ := weightSpace_rationalWeylRep_self_ne_bot ℂ l
  obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (R := ℂ) (M := M) ht
  have hur (i j : Fin r) (hij : i < j) (t : ℂ) : σ (transvectionUnit hij.ne t) u = u :=
    rationalWeylRep_apply_transvectionUnit_eq_self l hij hu t
  exact ⟨u, hu0, hu, hur, initialHighestLineInIrred
    (M := M) (σ := σ) (isRationalRep_rationalWeylRep r l) hu0 hu hur⟩

set_option maxSynthPendingDepth 4 in
set_option maxHeartbeats 3500000 in
private theorem initialCanonicalBlockLine {r : ℕ} (l : DominantWeight (r+1))
    (μ : DominantWeight r) (hμ : Interlaces l.1 μ.1) :
    ∃ w : InitialWeylCarrier (r+1) l.detShiftShape,
      w ≠ 0 ∧ ∀ x : InitialWeylCarrier (r+1) l.detShiftShape,
        x ∈ (ℂ ∙ w : Submodule ℂ (InitialWeylCarrier (r+1) l.detShiftShape)) ↔
        x ∈ weightSpace ((rationalWeylRep ℂ (r+1) l).comp (glBlockSucc ℂ r)) μ.1 ∧
        ∀ (i j : Fin r) (hij : i < j) (t : ℂ),
          rationalWeylRep ℂ (r+1) l (glBlockSucc ℂ r (transvectionUnit hij.ne t)) x = x := by
  classical
  let I := ↥(interlacingWeights l)
  let M (a : I) := ↥(weylModuleOfShape ℂ r (a : DominantWeight r).detShiftShape).toSubmodule
  let _ (a : I) : AddCommGroup (M a) := inferInstanceAs (AddCommGroup
    ↥(weylModuleOfShape ℂ r (a : DominantWeight r).detShiftShape).toSubmodule)
  let _ (a : I) : Module ℂ (M a) := inferInstanceAs (Module ℂ
    ↥(weylModuleOfShape ℂ r (a : DominantWeight r).detShiftShape).toSubmodule)
  let σa (a : I) : Representation ℂ (GL (Fin r) ℂ) (M a) := rationalWeylRep ℂ r a
  obtain ⟨f⟩ := nonempty_equiv_rationalWeylRep_comp_glBlockSucc r l
  let a₀ : I := ⟨μ, mem_interlacingWeights.mpr hμ⟩
  let row (a : I) : Fin r → ℤ := (a : DominantWeight r).1
  have htop (a : I) := initialWeylTopCertificate (a : DominantWeight r)
  let u (a : I) : M a := (htop a).choose
  have hu0 (a : I) : u a ≠ 0 := (htop a).choose_spec.1
  have hu (a : I) : u a ∈ weightSpace (σa a) (row a) := (htop a).choose_spec.2.1
  have hur (a : I) (i j : Fin r) (hij : i < j) (t : ℂ) :
      σa a (transvectionUnit hij.ne t) (u a) = u a := (htop a).choose_spec.2.2.1 i j hij t
  have hline (a : I) (ν : Fin r → ℤ) (x : M a) (hx : x ∈ weightSpace (σa a) ν)
      (hrx : ∀ (i j : Fin r) (hij : i < j) (t : ℂ), σa a (transvectionUnit hij.ne t) x = x) :
      x = 0 ∨ ν = row a ∧ ∃ b : ℂ, b • u a = x :=
    (htop a).choose_spec.2.2.2 ν x hx hrx
  let τ : Representation ℂ (GL (Fin r) ℂ)
      ↥(weylModuleOfShape ℂ (r+1) l.detShiftShape).toSubmodule :=
      (rationalWeylRep ℂ (r+1) l).comp (glBlockSucc ℂ r)
  have ff : Representation.Equiv τ (Representation.directSum σa) := f
  exact initialDirectSumHighestLine M (τ := τ) (σ := σa) ff row
    (fun _ _ h => Subtype.ext (Subtype.ext h)) u hu0 hu hur hline a₀


private theorem initialBlockHighestLine {r : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ (GL (Fin (r + 1)) ℂ) V} [ρ.IsIrreducible]
    (hρ : IsRationalRep ρ) (l : DominantWeight (r + 1))
    {v : V} (hv0 : v ≠ 0) (hv : v ∈ weightSpace ρ l.1)
    (hr : ∀ (i j : Fin (r+1)) (hij : i < j) (t : ℂ), ρ (transvectionUnit hij.ne t) v = v)
    (μ : DominantWeight r) (hμ : Interlaces l.1 μ.1) :
    ∃ w : V, w ≠ 0 ∧ ∀ x : V,
      x ∈ (ℂ ∙ w : Submodule ℂ V) ↔
        x ∈ weightSpace (ρ.comp (glBlockSucc ℂ r)) μ.1 ∧
        ∀ (i j : Fin r) (hij : i < j) (t : ℂ),
          ρ (glBlockSucc ℂ r (transvectionUnit hij.ne t)) x = x := by
  obtain ⟨e⟩ := initialWeylModelEquiv hρ l hv0 hv hr
  obtain ⟨w, hw0, hw⟩ := initialCanonicalBlockLine l μ hμ
  let σ := rationalWeylRep ℂ (r+1) l
  let eblock : Representation.Equiv (ρ.comp (glBlockSucc ℂ r)) (σ.comp (glBlockSucc ℂ r)) :=
    Representation.Equiv.mk e.toLinearEquiv fun g =>
      e.toIntertwiningMap.isIntertwining' (glBlockSucc ℂ r g)
  have hmem (x : V) : x ∈ (ℂ ∙ eblock.symm w : Submodule ℂ V) ↔
      eblock x ∈ (ℂ ∙ w : Submodule ℂ _) := by
    simp only [Submodule.mem_span_singleton]
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨a, by rw [map_smul, Representation.Equiv.apply_symm_apply]⟩
    · rintro ⟨a, ha⟩
      refine ⟨a, eblock.injective ?_⟩
      change eblock (a • eblock.symm w) = eblock x
      rw [map_smul, Representation.Equiv.apply_symm_apply]
      exact ha
  have hzero : eblock.symm w ≠ 0 := fun h =>
    hw0 (by simpa only [Representation.Equiv.apply_symm_apply, map_zero] using congrArg eblock h)
  refine ⟨eblock.symm w, hzero, fun x => ?_⟩
  rw [hmem, hw]
  have hmap (g : GL (Fin r) ℂ) :
      eblock (ρ (glBlockSucc ℂ r g) x) = σ (glBlockSucc ℂ r g) (eblock x) :=
    LinearMap.congr_fun (eblock.toIntertwiningMap.isIntertwining' g) x
  have hwgt : eblock x ∈ weightSpace (σ.comp (glBlockSucc ℂ r)) μ.1 ↔
      x ∈ weightSpace (ρ.comp (glBlockSucc ℂ r)) μ.1 := by
    rw [mem_weightSpace_iff, mem_weightSpace_iff]
    simp only [MonoidHom.comp_apply, ← hmap, ← map_smul, EmbeddingLike.apply_eq_iff_eq]
  rw [hwgt]
  refine and_congr_right fun _ => ?_
  constructor
  · intro hh i j hij t
    apply eblock.injective
    exact (hmap (transvectionUnit hij.ne t)).trans (hh i j hij t)
  · intro hh i j hij t
    exact (hmap (transvectionUnit hij.ne t)).symm.trans
      (congrArg eblock (hh i j hij t))

end


section
open TauCeti Finset Representation
attribute [local instance 100] LieRing.ofAssociativeRing

private theorem initialScalarAction {r : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ (GL (Fin r) ℂ) V} [ρ.IsIrreducible]
    {γ : Fin r → ℤ} {v : V} (hv0 : v ≠ 0) (hv : v ∈ weightSpace ρ γ)
    (z : ℂˣ) (x : V) :
    ρ (Matrix.GeneralLinearGroup.scalar (Fin r) z) x =
      ((z ^ (∑ i, γ i) : ℂˣ) : ℂ) • x := by
  let a : ℂ := ((z ^ (∑ i, γ i) : ℂˣ) : ℂ)
  let f : Module.End ℂ V := ρ (Matrix.GeneralLinearGroup.scalar (Fin r) z) - a • LinearMap.id
  have hf : ∀ g y, f (ρ g y) = ρ g (f y) := by
    intro g y
    have hc := congrArg (fun g' ↦ ρ g' y) (Matrix.GeneralLinearGroup.scalar_commute z g)
    simpa [f, map_mul, mul_apply_eq_comp] using hc
  let F := f.intertwiningMap_of_isIntertwiningMap ρ ρ hf
  have hvf : F v = 0 := by
    have h := apply_scalar_of_mem_weightSpace hv z
    simpa [F, f, a] using sub_eq_zero.mpr h
  have hF : F = 0 := (Representation.IsIrreducible.injective_or_eq_zero F).resolve_left
    fun hinj => hv0 (hinj (hvf.trans (map_zero F).symm))
  have h := DFunLike.congr_fun hF x
  simpa [F, f, a, sub_eq_zero] using h

private theorem initialBlockWeight {r : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ (GL (Fin (r+1)) ℂ) V} [ρ.IsIrreducible]
    {γ : Fin (r+1) → ℤ} {v : V} (hv0 : v ≠ 0) (hv : v ∈ weightSpace ρ γ)
    (μ : Fin r → ℤ) (x : V) :
    x ∈ weightSpace (ρ.comp (glBlockSucc ℂ r)) μ ↔
      x ∈ weightSpace ρ (Fin.snoc μ ((∑ i, γ i) - (∑ i, μ i))) := by
  let b := (∑ i, γ i) - (∑ i, μ i)
  have char_snoc (t : Fin (r+1) → ℂˣ) :
      weightChar ℂ (Fin.snoc μ b) t =
        (∏ i : Fin r, t i.castSucc ^ μ i) * t (Fin.last r) ^ b := by
    rw [weightChar_apply, torusCharacter_def, Fin.prod_univ_castSucc]
    simp
  constructor
  · intro hx
    apply (mem_weightSpace_iff _ _ _).mpr
    intro t
    let z := t (Fin.last r)
    let s : Fin r → ℂˣ := fun i => t i.castSucc / z
    have ht : t = (Fin.snoc s 1) * (fun _ => z) := by
      funext i
      induction i using Fin.lastCases with
      | last => simp [z]
      | cast i => simp [s]
    have hdiag : diagGL t = glBlockSucc ℂ r (diagGL s) *
        Matrix.GeneralLinearGroup.scalar (Fin (r+1)) z := by
      rw [glBlockSucc_diagGL, ← diagGL_const, ← map_mul, ← ht]
    have hxs := apply_of_mem_weightSpace hx s
    change ρ (glBlockSucc ℂ r (diagGL s)) x = _ at hxs
    rw [hdiag, map_mul, mul_apply_eq_comp, initialScalarAction hv0 hv, map_smul, hxs,
      smul_smul]
    congr 1
    rw [← Units.val_mul]
    apply Units.ext_iff.mp
    rw [char_snoc, weightChar_apply, torusCharacter_def]
    simp only [s, div_zpow, Finset.prod_div_distrib, Finset.prod_zpow_eq_zpow_sum, b, z]
    simp only [zpow_sub, div_eq_mul_inv]
    ac_rfl
  · intro hx
    apply (mem_weightSpace_iff _ _ _).mpr
    intro t
    change ρ (glBlockSucc ℂ r (diagGL t)) x = _
    rw [glBlockSucc_diagGL, apply_of_mem_weightSpace hx, char_snoc]
    simp [weightChar_apply, torusCharacter_def]

private theorem initialFinRotateCastSucc {r : ℕ} (i : Fin r) :
    finRotate (r+1) i.castSucc = i.succ := by
  apply Fin.ext
  rw [coe_finRotate_of_ne_last (Fin.castSucc_lt_last i).ne, Fin.val_succ, Fin.val_castSucc]

private theorem initialBlockTransvection {r : ℕ} {i j : Fin r} (hij : i ≠ j) (t : ℂ) :
    glBlockSucc ℂ r (transvectionUnit hij t) =
      transvectionUnit (i := i.castSucc) (j := j.castSucc)
        (fun h => hij (Fin.castSucc_inj.mp h)) t := by
  apply Units.ext
  rw [coe_glBlockSucc, coe_transvectionUnit, coe_transvectionUnit]
  ext a b
  induction a using Fin.lastCases with
  | last =>
    induction b using Fin.lastCases with
    | last => simp [Matrix.transvection, Matrix.single_apply, Matrix.one_apply]
    | cast b => simp [Matrix.transvection, Matrix.single_apply, Matrix.one_apply,
        (Fin.castSucc_lt_last i).ne, (Fin.castSucc_lt_last b).ne.symm]
  | cast a =>
    induction b using Fin.lastCases with
    | last => simp [Matrix.transvection, Matrix.single_apply, Matrix.one_apply,
        (Fin.castSucc_lt_last j).ne]
    | cast b => simp [Matrix.transvection, Matrix.single_apply, Matrix.one_apply]

private theorem initialCycleHighest {r : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (GL (Fin (r+1)) ℂ) V) (x : V) :
    let g := permutationGL (k := ℂ) (finRotate (r+1))
    (∀ (i j : Fin r) (hij : i < j) (t : ℂ),
      ρ (glBlockSucc ℂ r (transvectionUnit hij.ne t)) x = x) ↔
    (∀ (i j : Fin (r+1)) (_hi : i ≠ 0) (hij : i < j) (t : ℂ),
      ρ (transvectionUnit hij.ne t) (ρ g x) = ρ g x) := by
  let σ := finRotate (r+1)
  let g : GL (Fin (r+1)) ℂ := permutationGL (k := ℂ) σ
  change (∀ (i j : Fin r) (hij : i < j) (t : ℂ), _) ↔
    (∀ (i j : Fin (r+1)) (hi : i ≠ 0) (hij : i < j) (t : ℂ),
      ρ (transvectionUnit hij.ne t) (ρ g x) = ρ g x)
  have hconj (i j : Fin r) (hij : i < j) (t : ℂ) :
      (transvectionUnit (Fin.succ_lt_succ_iff.mpr hij).ne t) * g =
        g * glBlockSucc ℂ r (transvectionUnit hij.ne t) := by
    have hi : σ.symm i.succ = i.castSucc := σ.symm_apply_eq.mpr (initialFinRotateCastSucc i).symm
    have hj : σ.symm j.succ = j.castSucc := σ.symm_apply_eq.mpr (initialFinRotateCastSucc j).symm
    apply inv_mul_eq_iff_eq_mul.mp
    rw [← mul_assoc, initialBlockTransvection]
    simp [g, hi, hj]
  have hpoint (i j : Fin r) (hij : i < j) (t : ℂ) :=
    congrArg (fun u => ρ u x) (hconj i j hij t)
  constructor
  · intro h i j hi hij t
    cases i using Fin.cases with
    | zero => exact (hi rfl).elim
    | succ i =>
      cases j using Fin.cases with
      | zero => exact (not_lt_of_ge (Fin.zero_le _) hij).elim
      | succ j =>
        have hh := hpoint i j (Fin.succ_lt_succ_iff.mp hij) t
        simp only [map_mul, mul_apply_eq_comp] at hh
        rw [hh, h i j (Fin.succ_lt_succ_iff.mp hij) t]
  · intro h i j hij t
    have hh := hpoint i j hij t
    simp only [map_mul, mul_apply_eq_comp] at hh
    have hz := (h i.succ j.succ (Fin.succ_ne_zero i) (Fin.succ_lt_succ_iff.mpr hij) t).symm.trans hh
    have hz' := congrArg (ρ g⁻¹) hz
    simpa only [← mul_apply_eq_comp, ← map_mul, ← mul_assoc, inv_mul_cancel, one_mul, map_one, one_apply_eq_self] using hz'.symm

private theorem initialCycleWeight {r : ℕ} (μ : Fin r → ℤ) (b : ℤ) :
    (Fin.snoc μ b) ∘ (finRotate (r+1)).symm = Fin.cons b μ := by
  funext i
  cases i using Fin.cases with
  | zero =>
    have h : (finRotate (r+1)).symm 0 = Fin.last r :=
      (finRotate (r+1)).symm_apply_eq.mpr finRotate_last.symm
    simp [h]
  | succ i =>
    have h : (finRotate (r+1)).symm i.succ = i.castSucc :=
      (finRotate (r+1)).symm_apply_eq.mpr (initialFinRotateCastSucc i).symm
    simp [h]

end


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

theorem InitialLeviHighestLine : (∀ (n : Nat) (γ : Fin (n + 2) → Int),
  Antitone γ →
  (∀ i : Fin (n + 2), 0 ≤ γ i) →
  ∀ (V : Type*) [AddCommGroup V] [Module Complex V] [Module.Finite Complex V]
    (ρ : Representation Complex (Matrix.GeneralLinearGroup (Fin (n + 2)) Complex) V),
  Representation.IsIrreducible ρ →
  ∀ (hpoly : TauCeti.IsPolynomialRep ρ),
  (∃ v : V, v ≠ 0 ∧ v ∈ TauCeti.weightSpace ρ γ ∧
    ∀ (i j : Fin (n + 2)) (hij : i < j) (z : Complex),
      ρ (TauCeti.transvectionUnit (ne_of_lt hij) z) v = v) →
  ∀ (B : V →ₛₗ[starRingEnd Complex] V →ₗ[Complex] Complex),
  (∀ x y : V, B y x = star (B x y)) →
  (∀ x : V, x ≠ 0 → 0 < Complex.re (B x x)) →
  (∀ (u : Matrix.unitaryGroup (Fin (n + 2)) Complex) (x y : V),
    B (ρ (Unitary.toUnits u) x) (ρ (Unitary.toUnits u) y) = B x y) →
  let dE : Fin (n + 2) → Fin (n + 2) → Module.End Complex V :=
    fun i j => TauCeti.IsRationalRep.differential
      (TauCeti.IsPolynomialRep.isRationalRep hpoly) (Matrix.single i j 1)
  (∀ (i j : Fin (n + 2)) (x y : V), B (dE i j x) y = B x (dE j i y)) →
  letI : Module Rat (Module.End Complex V) :=
    Module.compHom (Module.End Complex V) (algebraMap Rat Complex)
  let F := dE 1 0
  let E := dE 0 1
  let H := dE 0 0 - dE 1 1
  let gW : Matrix.GeneralLinearGroup (Fin (n + 2)) Complex :=
    TauCeti.transvectionWeylElement (show (1 : Fin (n + 2)) ≠ 0 from Ne.symm Fin.zero_ne_one)
  let W := ρ gW
  ∀ (c : Fin n → Int),
  (∀ j : Fin n, γ (Fin.castSucc (Fin.succ j)) ≥ c j ∧ c j ≥ γ (Fin.succ (Fin.succ j))) →
  let p := γ 0 - γ 1
  let s : Fin n → Int := fun j => c j - γ (Fin.succ (Fin.succ j))
  let S := Finset.sum Finset.univ s
  let k := p - S
  let b : Fin n → Int := fun j => γ 1 - c j + ((j.val : Int) + 2)
  let a : Fin n → Int := fun j => b j + s j
  0 ≤ k →
  let μ : Fin (n + 2) → Int := Fin.cons (γ 0 - S) (Fin.cons (γ 1) c)
  ((gW : Matrix (Fin (n + 2)) (Fin (n + 2)) Complex) =
    1 - Matrix.single 0 0 1 - Matrix.single 1 1 1 + Matrix.single 1 0 1 - Matrix.single 0 1 1) ∧
  W = IsNilpotent.exp F * IsNilpotent.exp (-E) * IsNilpotent.exp F ∧
  (∀ j : Fin n,
    2 ≤ (j.val : Int) + 2 ∧ (j.val : Int) + 2 ≤ b j ∧
      a j = γ 1 - γ (Fin.succ (Fin.succ j)) + ((j.val : Int) + 2)) ∧
  ∃! L : Submodule Complex V,
    Module.finrank Complex L = 1 ∧
    (∀ v : V, v ∈ L ↔ v ∈ TauCeti.weightSpace ρ μ ∧
      ∀ i j : Fin (n + 2), i ≠ 0 → i < j → dE i j v = 0) ∧
    (∃ w : V, w ∈ L ∧ B w w = 1) ∧
    (∀ v : V, v ∈ L → H v = (k : Complex) • v)) :=
(by
  classical
  intro n γ hγ _ V _ _ _ ρ hIrred hpoly htop B hsym hpos _
  intro dE _ F E H gW W c hc p s S k b a _ μ
  letI := hIrred
  let hρ := TauCeti.IsPolynomialRep.isRationalRep hpoly
  -- Page 1 gives the signed Weyl word. WeylRootPowerOverlapTransfer starts
  -- with a normalized vector and establishes conjugation. The finite series uses
  -- the linear term of the actual transvection action, with the
  -- coefficient of each higher power determined by its addition law.
  refine ⟨initialWeylMatrix (Ne.symm Fin.zero_ne_one), ?_, ?_, ?_⟩
  · change ρ (TauCeti.transvectionWeylElement (Ne.symm Fin.zero_ne_one)) = _
    rw [TauCeti.transvectionWeylElement_def, map_mul, map_mul]
    rw [(branchingTransvectionExp hρ (Ne.symm Fin.zero_ne_one) 1).2,
      (branchingTransvectionExp hρ Fin.zero_ne_one (-1)).2,
      one_smul, neg_one_smul]
  · intro j
    have hle : (1 : Fin (n+2)) ≤ Fin.castSucc (Fin.succ j) := by
      exact Nat.succ_le_succ (Nat.zero_le j.val)
    have hγc := (hc j).1.trans (hγ hle)
    dsimp [a, b, s]
    omega
  · obtain ⟨v, hv0, hv, hvroot⟩ := htop
    let ν : Fin (n+1) → ℤ := Fin.cons (γ 1) c
    have hν : TauCeti.Interlaces γ ν := by
      rw [TauCeti.interlaces_iff]
      intro i
      cases i using Fin.cases with
      | zero =>
        change γ 1 ≤ γ 0 ∧ γ 1 ≤ γ 1
        exact ⟨hγ (Fin.zero_le _), le_rfl⟩
      | succ j =>
        exact ⟨(hc j).1, (hc j).2⟩
    have hμ : Fin.cons ((∑ i, γ i) - ∑ i, ν i) ν = μ := by
      have htotal : (∑ i, γ i) - (∑ i, ν i) = γ 0 - S := by
        rw [Fin.sum_univ_succ, Fin.sum_univ_succ (fun i : Fin (n+1) => γ i.succ),
          Fin.sum_univ_succ ν]
        simp only [ν, Fin.cons_zero, Fin.cons_succ]
        change γ 0 + (γ 1 + ∑ i : Fin n, γ (Fin.succ (Fin.succ i))) -
          (γ 1 + ∑ i : Fin n, c i) = γ 0 - (∑ j : Fin n, (c j - γ (Fin.succ (Fin.succ j))))
        rw [Finset.sum_sub_distrib]
        omega
      rw [htotal]
    -- The setup on page 1 asserts multiplicity one. The ordered block
    -- used before (1) supplies the Levi constituent. Its top line is
    -- selected inside the actual representation by the weight and root
    -- equations. The formulas (1) and (2) concern later steps.
    obtain ⟨w, hw0, hw⟩ := branchingLeviHighestLineOfInterlaces hρ hγ hv0 hv hvroot ν hν
    rw [hμ] at hw
    let L : Submodule ℂ V := ℂ ∙ w
    refine ⟨L, ⟨?_, hw, initialNormalize B hsym hpos hw0, ?_⟩, ?_⟩
    · exact (LinearEquiv.toSpanNonzeroSingleton ℂ V w hw0).finrank_eq.symm.trans
        (CommSemiring.finrank_self ℂ)
    · intro x hx
      have hwt := (hw x).mp hx |>.1
      have h0 := hρ.differential_single_self_apply_of_mem_weightSpace hwt 0
      have h1 := hρ.differential_single_self_apply_of_mem_weightSpace hwt 1
      change dE 0 0 x = _ at h0
      change dE 1 1 x = _ at h1
      change (dE 0 0 - dE 1 1) x = _
      rw [LinearMap.sub_apply, h0, h1, ← sub_smul]
      congr 1
      change ((γ 0 - S : ℤ) : ℂ) - (γ 1 : ℂ) = ((γ 0 - γ 1 - S : ℤ) : ℂ)
      push_cast
      ring
    · intro U hU
      exact Submodule.ext fun x => (hU.2.1 x).trans (hw x).symm)

#print axioms InitialLeviHighestLine
#print axioms branchingLeviHighestLineOfInterlaces

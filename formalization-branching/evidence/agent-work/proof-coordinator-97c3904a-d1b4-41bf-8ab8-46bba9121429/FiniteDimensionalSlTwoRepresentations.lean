import Mathlib.Analysis.Complex.Polynomial.Basic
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

private abbrev complexSlTwo := LieAlgebra.SpecialLinear.sl (Fin 2) Complex

private abbrev complexSlTwoH : complexSlTwo :=
  LieAlgebra.SpecialLinear.singleSubSingle (0 : Fin 2) 1 (1 : Complex)

private theorem complexSlTwoIrreducibleWeights
    (V : Type*) [AddCommGroup V] [Module Complex V]
    [LieRingModule complexSlTwo V] [LieModule Complex complexSlTwo V]
    [FiniteDimensional Complex V] [LieModule.IsIrreducible Complex complexSlTwo V] :
    let H := LieModule.toEnd Complex complexSlTwo V complexSlTwoH
    ∃ m : Nat, Module.finrank Complex V = m + 1 ∧
      (∃ b : Module.Basis (Fin (m + 1)) Complex V,
        ∀ i, H (b i) = ((m : Complex) - 2 * (Fin.val i : Complex)) • b i) ∧
      ∀ i : Fin (m + 1), Module.finrank Complex
        (Module.End.eigenspace H ((m : Complex) - 2 * (Fin.val i : Complex))) = 1 := by
  classical
  -- Steps 1.2, 2.1 and 3.1. Use the classification's primitive-vector
  -- construction of the highest-weight string in place of selecting an
  -- eigenvalue of maximal real part. Over ℂ, triangularizability is automatic.
  -- Transport the standard eigenbasis and the individual eigenspaces.
  obtain ⟨m, ⟨e⟩⟩ := (TauCeti.Sl2Std.existsUnique_nonempty_lieModuleEquiv (K := Complex) V).exists
  let H := LieModule.toEnd Complex complexSlTwo V complexSlTwoH
  let D := TauCeti.Sl2Std.diag Complex m
  have intertwine (v : V) : e (H v) = D (e v) := by
    change e ⁅complexSlTwoH, v⁆ = D (e v)
    calc
      e ⁅complexSlTwoH, v⁆ = ⁅complexSlTwoH, e v⁆ := e.map_lie _ _
      _ = D (e v) := by
        rw [show complexSlTwoH = TauCeti.slFinTwoBasis Complex 2 from
          (TauCeti.slFinTwoBasis_two (R := Complex)).symm]
        exact TauCeti.Sl2Std.lie_slFinTwoBasis_two (e v)
  let b := TauCeti.Sl2Std.basis Complex m
  refine ⟨m, e.toLinearEquiv.finrank_eq.trans TauCeti.Sl2Std.finrank_eq, ⟨b.map
    e.toLinearEquiv.symm, ?_⟩, ?_⟩
  · intro i
    change H ((b.map e.toLinearEquiv.symm) i) =
      ((m : Complex) - 2 * (Fin.val i : Complex)) • (b.map e.toLinearEquiv.symm) i
    rw [Module.Basis.map_apply]
    apply e.injective
    rw [intertwine, map_smul]
    change D (e.toLinearEquiv (e.toLinearEquiv.symm (b i))) =
      ((m : Complex) - 2 * (Fin.val i : Complex)) • e.toLinearEquiv (e.toLinearEquiv.symm (b i))
    rw [LinearEquiv.apply_symm_apply]
    exact TauCeti.Sl2Std.diag_basis i
  · intro i
    let a : Complex := (m : Complex) - 2 * (Fin.val i : Complex)
    have hmap : (H.eigenspace a).map e.toLinearEquiv.toLinearMap = D.eigenspace a := by
      ext x
      constructor
      · rintro ⟨v, hv, rfl⟩
        have hv' := Module.End.mem_eigenspace_iff.mp hv
        exact Module.End.mem_eigenspace_iff.mpr (by
          change D (e v) = a • e v
          rw [← intertwine, hv', map_smul])
      · intro hx
        have hx' := Module.End.mem_eigenspace_iff.mp hx
        refine ⟨e.symm x, Module.End.mem_eigenspace_iff.mpr ?_, e.apply_symm_apply x⟩
        apply e.injective
        rw [intertwine, map_smul, e.apply_symm_apply, hx']
    exact (e.toLinearEquiv.ofSubmodules _ _ hmap).finrank_eq.trans
      (TauCeti.Sl2Std.finrank_eigenspace_diag i)

theorem FiniteDimensionalSlTwoRepresentations : (let L := LieAlgebra.SpecialLinear.sl (Fin 2) Complex
∀ (V : Type*) [AddCommGroup V] [Module Complex V]
  [LieRingModule L V] [LieModule Complex L V] [FiniteDimensional Complex V],
  let h : L := LieAlgebra.SpecialLinear.singleSubSingle (0 : Fin 2) 1 (1 : Complex)
  let H := LieModule.toEnd Complex L V h
  (∃ (k : Nat) (S : Fin k → LieSubmodule Complex L V),
    DirectSum.IsInternal (fun i => LieSubmodule.toSubmodule (S i)) ∧
      ∀ i, LieModule.IsIrreducible Complex L (S i)) ∧
  (Nontrivial V → LieModule.IsIrreducible Complex L V →
    ∃ m : Nat,
      Module.finrank Complex V = m + 1 ∧
      (∃ b : Module.Basis (Fin (m + 1)) Complex V,
        ∀ i, H (b i) = ((m : Complex) - 2 * (Fin.val i : Complex)) • b i) ∧
      ∀ i : Fin (m + 1),
        Module.finrank Complex
          (Module.End.eigenspace H ((m : Complex) - 2 * (Fin.val i : Complex))) = 1) ∧
  (Nontrivial V →
    ∃ b : Module.Basis (Fin (Module.finrank Complex V)) Complex V,
      ∀ i, ∃ z : Int, H (b i) = (z : Complex) • b i)) :=
(by
  classical
  dsimp only
  intro V _ _ _ _ _
  -- Step 1.1. Apply TauCeti's sl₂ complement theorem in place of the
  -- Killing-form computation and general Weyl theorem. Adapt the independent
  -- atoms argument of TauCeti.Algebra.Lie.Submodule.Decomposition (Tau Ceti
  -- contributors, Apache-2.0) to package the complements as an internal sum.
  -- The portal's step 4.1 calls the zero case vacuous. Part (i) is satisfied
  -- by the empty direct sum, which the independent-atoms construction allows.
  have : ComplementedLattice (LieSubmodule Complex complexSlTwo V) :=
    ⟨TauCeti.exists_isCompl_sl_fin_two⟩
  obtain ⟨A, hIndep, hSpan, hAtom⟩ :=
    exists_sSupIndep_of_sSup_atoms_eq_top
      (α := LieSubmodule Complex complexSlTwo V) sSup_atoms_eq_top
  have : Fintype A := (WellFoundedGT.finite_of_sSupIndep hIndep).fintype
  let index := (Fintype.equivFin A).symm
  let S : Fin (Fintype.card A) → LieSubmodule Complex complexSlTwo V := fun i => index i
  have hInternal : DirectSum.IsInternal (fun i => (S i).toSubmodule) := by
    refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ?_ ?_
    · rw [LieSubmodule.iSupIndep_toSubmodule]
      exact ((sSupIndep_iff A).mp hIndep).comp index.injective
    · rw [LieSubmodule.iSup_toSubmodule_eq_top]
      change (⨆ i, ((index i : A) : LieSubmodule Complex complexSlTwo V)) = ⊤
      rw [index.iSup_comp (g := fun s : A => (s : LieSubmodule Complex complexSlTwo V)),
        ← sSup_eq_iSup']
      exact hSpan
  have hIrred (i : Fin (Fintype.card A)) : LieModule.IsIrreducible Complex complexSlTwo (S i) :=
    (TauCeti.isIrreducible_iff_isAtom (S i)).mpr (hAtom (index i).property)
  refine ⟨⟨Fintype.card A, S, hInternal, hIrred⟩, ?_, ?_⟩
  · intro _ hV
    have := hV
    exact complexSlTwoIrreducibleWeights V
  · intro _
    -- Step 4.1. Collect the bases of the actual Lie submodules and reindex
    -- their disjoint union by the dimension of V.
    have hBases (i : Fin (Fintype.card A)) :=
      have := hIrred i
      complexSlTwoIrreducibleWeights (S i)
    choose m hm using hBases
    choose b hb using fun i => (hm i).2.1
    let B := hInternal.collectedBasis b
    let reindex := Fintype.equivFinOfCardEq (Module.finrank_eq_card_basis B).symm
    refine ⟨B.reindex reindex, ?_⟩
    intro i
    let j := reindex.symm i
    refine ⟨(m j.1 : Int) - 2 * (j.2.val : Int), ?_⟩
    rw [Module.Basis.reindex_apply]
    change LieModule.toEnd Complex complexSlTwo V complexSlTwoH (B j) =
      (((m j.1 : Int) - 2 * (j.2.val : Int) : Int) : Complex) • B j
    have hBj : B j = (b j.1 j.2 : V) :=
      congrFun (hInternal.collectedBasis_coe b) j
    rw [hBj, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, Int.cast_natCast]
    exact congrArg (fun v : S j.1 => (v : V)) (hb j.1 j.2))

#print axioms FiniteDimensionalSlTwoRepresentations

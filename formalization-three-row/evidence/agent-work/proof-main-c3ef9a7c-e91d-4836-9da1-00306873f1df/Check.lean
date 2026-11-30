import TauCeti.RepresentationTheory.Symmetric.FrobeniusCharacteristic
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Bialternant
import TauCeti.RepresentationTheory.Induction.Permutation
import TauCeti.RepresentationTheory.Induction.FiniteDimensional.Adjunction
import TauCeti.GroupTheory.Perm.WreathProduct.Basic

set_option maxHeartbeats 2000000

theorem ThreeVariableSchurSpecialization : (
∀ (n d : Nat) (_hThree : 3 ≤ d) (hDegree : n ≤ d)
    (p : TauCeti.symmetricHomogeneousSubmodule (Fin d) Complex n),
  ∃ q : TauCeti.symmetricHomogeneousSubmodule (Fin 3) Complex n,
    (q : MvPolynomial (Fin 3) Complex) =
      MvPolynomial.aeval
        (fun i : Fin d =>
          if hi : i.val < 3 then MvPolynomial.X (⟨i.val, hi⟩ : Fin 3) else 0)
        (p : MvPolynomial (Fin d) Complex) ∧
    ∀ μ : {ν : Nat.Partition n // Multiset.card (Nat.Partition.parts ν) ≤ Fintype.card (Fin 3)},
      (TauCeti.schurPolyBasis (Fin 3) Complex n).repr q μ =
        (TauCeti.schurPolyBasis (Fin d) Complex n).repr p
          ⟨μ.val, by simpa only [Fintype.card_fin] using
            Nat.le_trans (Nat.Partition.card_parts_le μ.val) hDegree⟩
) :=
(by
  classical
  intro n d hThree hDegree p
  let restrict (k : Nat) : Fin k → MvPolynomial (Fin 3) Complex :=
    fun i => if hi : i.val < 3 then MvPolynomial.X (⟨i.val, hi⟩ : Fin 3) else 0
  -- Xiao, Lemma 3 (p. 2), final step. Specialize one variable at a time.
  -- Literature correction in Xiao, §5. Dörfler–Ikenmeyer–Panova, 18 March 2020
  -- NSF preprint, Proposition 4.5 (PDF p. 10), uses [a]_q in its repeated-monomial
  -- term. Repeating second exponent j contributes q^(2*j), giving [a]_(q^2).
  -- For a = b = 4 and (11,3,2), the six counts in Xiao's Lemma 3 give
  -- 14 - 10 - 9 + 5 + 4 - 3 = 1, while the propagated Proposition 4.8
  -- formula (PDF p. 12) gives 3. Xiao's Lemma 2 uses the corrected weights.
  -- This specialization holds for every symmetric homogeneous p.
  -- https://par.nsf.gov/servlets/purl/10173796
  -- TauCeti states the one-variable result for diagrams, so transport it through the
  -- alphabet equivalences for partition-indexed Schur polynomials.
  have hLast (k : Nat) (μ : Nat.Partition n) :
      MvPolynomial.aeval (Fin.snoc
        (MvPolynomial.X : Fin k → MvPolynomial (Fin k) Complex) 0)
        (TauCeti.schurPoly (Fin (k + 1)) Complex μ) =
      TauCeti.schurPoly (Fin k) Complex μ := by
    rw [TauCeti.schurPoly_eq_rename, TauCeti.schurPoly_eq_rename,
      TauCeti.rename_diagramSchurPoly, TauCeti.rename_diagramSchurPoly,
      TauCeti.aeval_snoc_zero_diagramSchurPoly]
  have hSpecialize (μ : Nat.Partition n) :
      ∀ k : Nat, 3 ≤ k →
        MvPolynomial.aeval (restrict k) (TauCeti.schurPoly (Fin k) Complex μ) =
          TauCeti.schurPoly (Fin 3) Complex μ := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
        have hX : restrict 3 = MvPolynomial.X := by
          funext i
          exact dite_eq_left i.isLt
        rw [hX, MvPolynomial.aeval_X_left_apply]
    | succ k hk ih =>
        let lastZero : MvPolynomial (Fin (k + 1)) Complex →ₐ[Complex]
            MvPolynomial (Fin k) Complex :=
          MvPolynomial.aeval (Fin.snoc (MvPolynomial.X : Fin k → _) 0)
        have hComposition :
            MvPolynomial.aeval (restrict (k + 1)) =
              (MvPolynomial.aeval (restrict k)).comp lastZero := by
          apply MvPolynomial.algHom_ext
          intro i
          refine Fin.lastCases ?_ (fun j => ?_) i
          · simp only [AlgHom.comp_apply, lastZero, MvPolynomial.aeval_X, Fin.snoc_last,
              map_zero, restrict, Fin.val_last, dite_eq_right (Nat.not_lt.mpr hk)]
          · simp only [AlgHom.comp_apply, lastZero, MvPolynomial.aeval_X, Fin.snoc_castSucc]
            rfl
        rw [hComposition, AlgHom.comp_apply, hLast k μ, ih]
  -- At the source rank every partition is a basis index, since its length is at most n.
  let e := TauCeti.partitionEquivSchurIndex (Fin d) n
    (by simpa only [Fintype.card_fin] using hDegree)
  let b := TauCeti.schurPolyBasis (Fin d) Complex n
  let c (μ : Nat.Partition n) : Complex := b.repr p (e μ)
  have hExpand :
      (p : MvPolynomial (Fin d) Complex) =
        ∑ μ : Nat.Partition n, c μ • TauCeti.schurPoly (Fin d) Complex μ := by
    have hBasis := congrArg
      (fun v : TauCeti.symmetricHomogeneousSubmodule (Fin d) Complex n =>
        (v : MvPolynomial (Fin d) Complex)) (b.sum_repr p)
    simp only [Submodule.coe_sum, Submodule.coe_smul, b, TauCeti.coe_schurPolyBasis] at hBasis
    rw [← hBasis]
    exact (Fintype.sum_equiv e _ _ fun μ => by
      simp only [c, b, e, TauCeti.partitionEquivSchurIndex_apply]).symm
  -- Keep the full partition sum through evaluation. The restricted-basis coordinate lemma
  -- removes longer shapes by vanishing and uses the basis property for uniqueness.
  let q : TauCeti.symmetricHomogeneousSubmodule (Fin 3) Complex n :=
    ⟨∑ μ : Nat.Partition n, c μ • TauCeti.schurPoly (Fin 3) Complex μ,
      Submodule.sum_smul_mem _ c fun μ _ =>
        TauCeti.schurPoly_mem_symmetricHomogeneousSubmodule μ⟩
  have hTarget : (q : MvPolynomial (Fin 3) Complex) =
      ∑ μ : Nat.Partition n, c μ • TauCeti.schurPoly (Fin 3) Complex μ := rfl
  refine ⟨q, ?_, ?_⟩
  · change (q : MvPolynomial (Fin 3) Complex) =
      MvPolynomial.aeval (restrict d) (p : MvPolynomial (Fin d) Complex)
    rw [hTarget, hExpand, map_sum]
    exact Finset.sum_congr rfl fun μ _ => by
      rw [map_smul, hSpecialize μ d hThree]
  · intro μ
    have hIndex : e μ.val =
        ⟨μ.val, by simpa only [Fintype.card_fin] using
          Nat.le_trans (Nat.Partition.card_parts_le μ.val) hDegree⟩ :=
      Subtype.ext (TauCeti.partitionEquivSchurIndex_apply _ _ _ _)
    have hc := TauCeti.schurPolyBasis_repr_of_coe_eq_sum hTarget μ
    simpa only [c, b, hIndex] using hc)

#print axioms ThreeVariableSchurSpecialization

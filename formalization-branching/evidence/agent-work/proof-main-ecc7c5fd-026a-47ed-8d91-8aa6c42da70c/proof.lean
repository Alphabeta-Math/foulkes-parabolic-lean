by
  intro m V _ _ D γ top X hdiag hupper hcyclic u v C
  -- Step 1. Match the increasing-column product in Molev (2.21).
  -- This determinant is the input to the raising coefficient (1) in Alphabeta Math's
  -- general-branching-overlap.tex. The index j starts at zero, giving shift u - j.
  let E : Matrix (Fin m) (Fin m) (Module.End Complex V) := Matrix.of X
  let Q := E.branchingCapelli_quantumMinor u id id
  have hC : C = Q := by
    dsimp only [C, Q]
    rw [Matrix.branchingCapelli_quantumMinor_eq_columnDet, Matrix.branchingCapelli_columnDet_apply]
    apply Finset.sum_congr rfl
    intro σ _
    rw [Units.smul_def, Int.cast_smul_eq_zsmul Complex]
    congr 1
    apply congrArg List.prod
    apply congrArg List.ofFn
    funext j
    simp only [Matrix.of_apply, E, id_eq, add_comm]
    split_ifs with h
    · rw [Algebra.algebraMap_eq_smul_one]
    · rfl
  -- Step 2. Establish the centrality invoked after Molev (2.21).
  -- The checked Tau Ceti argument uses adjacent column alternation and the
  -- ordered-product commutator formula in place of exterior coefficient extraction.
  -- The Lie hom gives the matrix-unit bracket, and id includes every row and column.
  have hE : E.branchingCapelli_HasMatrixUnitLieRelations := by
    intro a b c d
    have h := D.map_lie (Matrix.single a b 1) (Matrix.single c d 1)
    rw [Matrix.lie_single_single, map_sub] at h
    simpa only [E, X, Matrix.of_apply, Ring.lie_def, one_mul, apply_ite D, map_zero] using h.symm
  have hcomm (a b : Fin m) : Commute (X a b) Q :=
    E.branchingCapelli_commute_quantumMinor_self hE u id
      (iff_of_true ⟨a, rfl⟩ ⟨b, rfl⟩)
  -- Step 3. Evaluate on the highest vector as in Molev (2.22). The rightmost
  -- column acts first. Its strictly upper entries
  -- kill top, so induction on the last-column expansion gives the product.
  let eigenvalue : Complex := ∏ j : Fin m, (u + γ j - (j.val : Complex))
  have htop : Q top = eigenvalue • top := by
    have h := E.branchingCapelli_quantumMinor_smul_of_highestWeight u
      (a := id) Function.injective_id top γ hupper hdiag
    simpa only [Q, eigenvalue, Module.End.smul_def, sub_add_eq_add_sub] using h
  -- Step 4. The eigenspace contains top and is invariant under every matrix unit.
  -- Cyclic generation therefore propagates the eigenvalue to the whole module.
  let W := LinearMap.ker (Q - eigenvalue • (1 : Module.End Complex V))
  have hw (x : V) : x ∈ W ↔ Q x = eigenvalue • x := by
    simp [W, LinearMap.mem_ker, sub_eq_zero]
  have hall : W = ⊤ := hcyclic W ((hw top).mpr htop) (by
    intro i j x hx
    have hc := congrArg (fun f : Module.End Complex V => f x) (hcomm i j).eq.symm
    change Q (X i j x) = X i j (Q x) at hc
    exact (hw _).mpr (by rw [hc, (hw x).mp hx, map_smul]))
  rw [hC]
  exact (hw v).mp (hall ▸ Submodule.mem_top)

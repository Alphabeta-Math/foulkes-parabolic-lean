by
  -- Corollary 6, p. 4, first paragraph. Use the reviewed rectangle, range,
  -- and two chain segments with the checked membership and rank proofs.
  dsimp only
  intro c
  refine ⟨FoulkesTwoRowChainProof.chain_partition c, ?_, ?_⟩
  · intro j hj
    have hjBound := Finset.mem_range.mp hj
    exact ⟨FoulkesTwoRowChainProof.chain_isChain c j,
      FoulkesTwoRowChainProof.chain_sum c j (by omega)⟩
  · -- Corollary 6's last equality uses §1's rectangle enumeration. Connect
    -- the recurrence to the sum over pairs coefficientwise via the registered
    -- GaussianRectangleEnumeration.2 at height 2, then reindex by the unique chain.
    -- Registered supplier source SHA-256
    -- 51a28d87196fcefb04d6725c5a0978f0be9aa1db9420f6a9324561ef0bd7cd5c.
    let rectangle := FoulkesTwoRowChainProof.rectangle c
    let indices := Finset.range (c / 2 + 1)
    let monomial (p : Nat × Nat) := (Polynomial.X : Polynomial Rat) ^ (p.1 + p.2)
    trans Finset.sum rectangle monomial
    · apply AddMonoidAlgebra.ext
      apply DFunLike.ext
      intro n
      exact (GaussianRectangleEnumeration.2 2 c n).trans
        (FoulkesTwoRowChainProof.rectangle_sum_coeff c n).symm
    · refine (FoulkesTwoRowChainProof.rectangle_sum_chains c).trans ?_
      change Finset.sum indices (fun j => Finset.sum (FoulkesTwoRowChainProof.chain c j) monomial) = _
      refine Finset.sum_congr rfl ?_
      intro j hj
      have hjBound := Finset.mem_range.mp hj
      exact FoulkesTwoRowChainProof.chain_sum c j (by omega)

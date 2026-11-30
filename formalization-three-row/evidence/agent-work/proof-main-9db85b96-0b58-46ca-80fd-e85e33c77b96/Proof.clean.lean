by
  intro a b r N shape G reindex H F multiplicity χ characteristic M Triple coordinateSum
    multisetCount termIndices counts weylTerms q qInteger gaussianInt gaussian P
    printedIndividual correctedThirdWeightTwo correctedIndividual
  -- Xiao, §2, orbit description: the unordered intersection-matrix supplier
  -- identifies these weights with the actual finite multiset cardinalities.
  have ha : 4 ≤ a := by decide
  have hb : 4 ≤ b := by decide
  have orbit (c s : Int) : M c s = (multisetCount c s : Complex) :=
    UnorderedIntersectionTripleWeights a b ha hb c s
  have hWeylTerms : weylTerms = List.map (fun n : Nat => (n : Complex)) counts := by
    change termIndices.map (fun p => M p.1 p.2) =
      (termIndices.map (fun p => multisetCount p.1 p.2)).map (fun n : Nat => (n : Complex))
    rw [List.map_map]
    apply List.map_congr_left
    intro p _
    exact orbit p.1 p.2

  -- Xiao, §2, Lemma 2: coefficient extraction uses the symbolic range
  -- condition s ≤ ab. Only the scalar q-Pascal coefficients are specialized.
  let weightPoly (c : Int) : Polynomial Complex :=
    Finset.sum (Finset.range (N + 1)) (fun s => Polynomial.monomial s (M c (s : Int)))
  have coeffWeight (c : Int) (s : Nat) (hs : s ≤ N) :
      (weightPoly c).coeff s = M c (s : Int) :=
    FoulkesRepeatedWeightCounterexampleProof.coeff_weight hs _
  have low :
      weightPoly 0 = Polynomial.map (Rat.castHom Complex) (P b) ∧
      weightPoly 1 = Polynomial.map (Rat.castHom Complex) (qInteger a * P (b - 1)) ∧
      weightPoly 2 = Polynomial.map (Rat.castHom Complex) correctedThirdWeightTwo :=
    LowThirdWeightFormulas a b ha hb
  have weight0 (s : Nat) (hs : s ≤ N) :
      M 0 (s : Int) = (((P b).coeff s : Rat) : Complex) := by
    rw [← coeffWeight 0 s hs, low.1, Polynomial.coeff_map]
    rfl
  have weight1 (s : Nat) (hs : s ≤ N) :
      M 1 (s : Int) = ((((qInteger a * P (b - 1)).coeff s) : Rat) : Complex) := by
    rw [← coeffWeight 1 s hs, low.2.1, Polynomial.coeff_map]
    rfl
  have weight2 (s : Nat) (hs : s ≤ N) :
      M 2 (s : Int) = (((correctedThirdWeightTwo.coeff s) : Rat) : Complex) := by
    rw [← coeffWeight 2 s hs, low.2.2, Polynomial.coeff_map]
    rfl
  obtain ⟨h23, h14, h22, h04, h12, h03⟩ :=
    FoulkesRepeatedWeightCounterexampleProof.weight_table
  have w23 : M 2 3 = 14 := by rw [weight2 3 (by decide)]; exact_mod_cast h23
  have w14 : M 1 4 = 10 := by rw [weight1 4 (by decide)]; exact_mod_cast h14
  have w22 : M 2 2 = 9 := by rw [weight2 2 (by decide)]; exact_mod_cast h22
  have w04 : M 0 4 = 5 := by rw [weight0 4 (by decide)]; exact_mod_cast h04
  have w12 : M 1 2 = 4 := by rw [weight1 2 (by decide)]; exact_mod_cast h12
  have w03 : M 0 3 = 3 := by rw [weight0 3 (by decide)]; exact_mod_cast h03

  have fiber (c s : Int) (k : Nat) (h : M c s = (k : Complex)) :
      multisetCount c s = k := by
    have hc := (orbit c s).symm.trans h
    exact_mod_cast hc
  have hCounts : counts = [14, 10, 9, 5, 4, 3] := by
    change [multisetCount 2 3, multisetCount 1 4, multisetCount 2 2,
      multisetCount 0 4, multisetCount 1 2, multisetCount 0 3] = _
    rw [fiber 2 3 14 (by exact_mod_cast w23), fiber 1 4 10 (by exact_mod_cast w14),
      fiber 2 2 9 (by exact_mod_cast w22), fiber 0 4 5 (by exact_mod_cast w04),
      fiber 1 2 4 (by exact_mod_cast w12), fiber 0 3 3 (by exact_mod_cast w03)]

  -- Xiao, §2, Lemma 3: the range hypotheses are 2 ≤ 3 and 2*3+2 ≤ 4*4.
  -- The instantiated first row is 11. In §5 the two negative and the
  -- two positive terms exchange positions within their respective signs.
  have signed :
      (multiplicity : Complex) = M 2 3 - M 2 2 - M 1 4 + M 1 2 + M 0 4 - M 0 3 :=
    (SixTermWeylExpansion a b r ha hb (by decide) (by decide)).2.2
  have signedInOrder :
      (multiplicity : Complex) = M 2 3 - M 1 4 - M 2 2 + M 0 4 + M 1 2 - M 0 3 := by
    rw [signed]
    ring
  have multOne : multiplicity = 1 := by
    rw [w23, w14, w22, w04, w12, w03] at signedInOrder
    norm_num at signedInOrder
    exact_mod_cast signedInOrder

  -- Xiao, §5 and the literature-error ledger. The 18 March 2020 NSF preprint
  -- of Dörfler–Ikenmeyer–Panova, Prop. 4.5 (PDF p. 10), replaces the diagonal
  -- contribution q^(2*j) by q^j. Prop. 4.8 (PDF p. 12) propagates the error.
  -- https://par.nsf.gov/servlets/purl/10173796
  -- RepeatedThirdWeightCorrection checks the propagated discrepancy in grouped
  -- weights. Here the reviewed endpoint uses the displayed Gaussian product
  -- from Prop. 4.8 with (1-q^4)/(1-q^2) simplified to 1+q^2, so we evaluate
  -- that precise form independently in degree 4. Lemma 2 gives the corrected 1.
  have corrected :
      AddMonoidAlgebra.coeff correctedIndividual (r + 1) = (multiplicity : Rat) := by
    rw [multOne]
    exact FoulkesRepeatedWeightCounterexampleProof.corrected_coefficient
  exact ⟨hWeylTerms, hCounts, signedInOrder, multOne,
    FoulkesRepeatedWeightCounterexampleProof.printed_coefficient, corrected⟩

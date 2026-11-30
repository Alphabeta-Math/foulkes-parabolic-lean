by
  classical
  open PositiveCountingProof in
  intro _ _ _ _ _ _ _ a b r ha hb hr hbound _ _ _ _ _ _ _ m _ _
  -- Theorem 5 (p. 4), step 1 of its proof in reading order. Apply the §3
  -- KOH expansion (Pak–Panova–Swanson, arXiv:2511.02312v3, Prop. 3.4).
  -- The ordered fold is needed for the marks. The expansion uses the same leaves
  -- as a multiset, and its sum and commutative product agree with the list folds.
  obtain ⟨leftTrees, hleft, hleftShift, hleftGauss⟩ := KohTreeExpansion (b - 3) 2 (by omega)
  obtain ⟨rightTrees, hright, hrightShift, hrightGauss⟩ := KohTreeExpansion (a - 2) b (by omega)
  change KohExpansionProof.gaussian (b - 3 + 2) 2 =
    ∑ T ∈ leftTrees, (Polynomial.X : Polynomial Rat) ^ (((b - 3) * 2 -
      (unorderedLabels T).sum) / 2) * ((unorderedLabels T).map (fun d => qInteger (d + 1))).prod
    at hleftGauss
  change KohExpansionProof.gaussian (a - 2 + b) b =
    ∑ T ∈ rightTrees, (Polynomial.X : Polynomial Rat) ^ (((a - 2) * b -
      (unorderedLabels T).sum) / 2) * ((unorderedLabels T).map (fun d => qInteger (d + 1))).prod
    at hrightGauss
  have hlIndex : b - 3 + 2 = b - 1 := by omega
  have hrIndex : a - 2 + b = a + b - 2 := by omega
  rw [hlIndex] at hleftGauss
  rw [hrIndex] at hrightGauss
  simp only [weight_ordered] at hleftGauss hrightGauss
  obtain ⟨pairs, hpairs⟩ := MarkedKohTreePairs a b r ha hb hr hbound
  refine ⟨pairs, hpairs, ?_⟩
  let treePair (p : Tree × Tree × List Int) : Tree × Tree := (p.1, p.2.1)
  let bases := leftTrees ×ˢ rightTrees
  have hmaps : (pairs : Set (Tree × Tree × List Int)).MapsTo treePair bases := by
    rintro ⟨L, R, marks⟩ h
    have hv := (hpairs L R marks).mp h
    exact Finset.mem_product.mpr ⟨(hleft L).mpr hv.1, (hright R).mpr hv.2.1⟩
  -- Theorem 5, step 2: the two shifts add to the unique shift for D = ab - 6.
  -- Step 3 applies the marking identity (Pak–Panova–Swanson, Lemma 4.2).
  -- Its first-half bound comes from 2*r+2 ≤ a*b. The coefficient guard
  -- implements the negative degree case.
  have hcount (p : Tree × Tree) (hp : p ∈ bases) :
      ((1 - Polynomial.X) * (treeWeight (b - 3) 2 p.1 * treeWeight (a - 2) b p.2)).coeff (r - 2) =
        ((pairs.filter (fun x => treePair x = p)).card : Rat) := by
    obtain ⟨hL, hR⟩ := Finset.mem_product.mp hp
    have hvL := (hleft p.1).mp hL
    have hvR := (hright p.2).mp hR
    obtain ⟨shift, hshift, markings, hmarks, hmarkCoeff⟩ :=
      QIntegerProductMarkingIdentity a b r ha hb hr hbound p.1 p.2 hvL hvR
    have hs := pairShift_eq ha hb
      (treeShift_spec (hleftShift p.1 hL)) (treeShift_spec (hrightShift p.2 hR)) hshift
    have hc := card_markings pairs p markings (fun marks =>
      (hpairs p.1 p.2 marks).trans ⟨fun h => (hmarks marks).mpr h.2.2,
        fun h => ⟨hvL, hvR, (hmarks marks).mp h⟩⟩)
    rw [pair_weight, hs, shifted_coeff hr]
    change (if (r : Int) - 2 - (shift : Int) < 0 then 0
      else ((1 - Polynomial.X) * labelProduct (orderedLabels p.1 ++ orderedLabels p.2)).coeff
        ((r : Int) - 2 - (shift : Int)).toNat) = (markings.card : Rat) at hmarkCoeff
    exact hmarkCoeff.trans (congrArg (fun n : Nat => (n : Rat)) hc)
  -- Theorem 5, step 4: sum over the fibres of the projection of the registered
  -- marked finset. Keeping that finset makes the final cardinality exact.
  have hcoeff :
      ((1 - Polynomial.X) * KohExpansionProof.gaussian (b - 1) 2 *
        KohExpansionProof.gaussian (a + b - 2) b).coeff (r - 2) = (pairs.card : Rat) := by
    rw [hleftGauss, hrightGauss, product_sum_coeff]
    change (∑ p ∈ bases, ((1 - Polynomial.X) *
      (treeWeight (b - 3) 2 p.1 * treeWeight (a - 2) b p.2)).coeff (r - 2)) = (pairs.card : Rat)
    rw [Finset.sum_congr rfl hcount, ← Nat.cast_sum, ← Finset.card_eq_sum_card_fiberwise hmaps]
  -- Step 5: Theorem 1 identifies the coefficient with the genuine Specht Hom
  -- dimension. Use its corrected weight computation. DIP's inspected NSF
  -- preprint of 18 March 2020 (https://par.nsf.gov/servlets/purl/10173796)
  -- uses [a]_q in Prop. 4.5 (p. 10) for repeated weights of degree 2*j.
  -- These contribute [a]_(q^2). Prop. 4.8 (p. 12) propagates the error.
  -- At (a,b) = (4,4) with shape (11,3,2), the six Weyl terms give
  -- 14-10-9+5+4-3 = 1, while the printed individual formula gives 3.
  -- GaussianProductMultiplicity uses the article's corrected Lemma 2.
  have hm := GaussianProductMultiplicity a b r ha hb hr hbound
  change (m : Complex) =
    ((1 - Polynomial.X) *
      (KohExpansionProof.gaussian (b - 1) 2).map (Rat.castHom Complex) *
      (KohExpansionProof.gaussian (a + b - 2) b).map (Rat.castHom Complex)).coeff (r - 2) at hm
  rw [complex_coeff, hcoeff, Rat.cast_natCast] at hm
  exact Nat.cast_injective hm

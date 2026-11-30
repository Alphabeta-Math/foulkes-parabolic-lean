by
  intro a b ha hb q qInteger gaussianInt gaussian P error printedThirdWeightTwo
    printedIndividual printedMultiplicity multiplicity
  have hs : error a b = error b a := FoulkesSwapDifferenceProof.symmetric a b ha hb
  refine ⟨hs, ?_⟩
  intro r hr hbound hswap
  -- Alphabeta Math §5, p. 4, uses Lemma 2 (repeated weight) and Lemma 3
  -- (Weyl coefficient). The registered correction gives printed minus actual
  -- at degree r+1 as the degree-r coefficient of this error. Use the same r
  -- in both orders, transporting its product bound along Nat.mul_comm.
  -- Dörfler–Ikenmeyer–Panova, 18 March 2020 NSF preprint,
  -- PDF pp. 10 and 12. https://par.nsf.gov/servlets/purl/10173796
  -- Proposition 4.5 uses [a]_q for the doubled monomials q^(2*j);
  -- the propagated Proposition 4.8 gives 3 at (a,b,λ)=(4,4,(11,3,2)),
  -- where the six Weyl terms 14-10-9+5+4-3 give 1.
  -- The cancellation below removes this error in the swap comparison of
  -- Proposition 4.9 and Corollary 4.10 for that inspected preprint.
  have hab : printedMultiplicity a b r - (multiplicity a b r hbound : Complex) =
      (Polynomial.map (Rat.castHom Complex) (error a b)).coeff r :=
    (RepeatedThirdWeightCorrection a b ha hb).2.2 r hr hbound
  have hba : printedMultiplicity b a r - (multiplicity b a r hswap : Complex) =
      (Polynomial.map (Rat.castHom Complex) (error b a)).coeff r :=
    (RepeatedThirdWeightCorrection b a hb ha).2.2 r hr hswap
  rw [hs, ← hba] at hab
  exact sub_eq_sub_iff_sub_eq_sub.mp hab

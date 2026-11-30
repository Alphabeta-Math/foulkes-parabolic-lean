by
  -- Alphabeta Math, three-row-two.pdf, p. 4, §4, Corollary 6.
  -- The proof is unnumbered there. The comments label its steps in order:
  -- 1. Two-row chains. 2. Specialization and the q-integer product.
  -- 3. First-half coefficient. 4. The pair count.
  --
  -- The multiplicity supplier uses the corrected third weights from §2.
  -- Dörfler–Ikenmeyer–Panova, 18 March 2020 NSF preprint, Prop. 4.5
  -- (PDF p. 10), gives [a]_q for the repeated third-weight-one contribution.
  -- A repeated second coordinate j contributes q^(2*j), giving [a]_(q^2).
  -- At a = b = 4 and shape (11,3,2), §5 computes the six Weyl terms as
  -- 14 - 10 - 9 + 5 + 4 - 3 = 1, whereas the propagated formula in
  -- Prop. 4.8 (PDF p. 12) gives 3. The registered Theorem 1 already uses
  -- the corrected count. Preprint: https://par.nsf.gov/servlets/purl/10173796
  intro b r hb hr hupper N first shape G reindex H F pairs
  let m := Module.finrank Complex (Quiver.Hom (TauCeti.spechtModuleℂ shape) F)
  change m = pairs.card
  apply (Nat.cast_inj (R := ℂ)).mp
  let toComplex := Polynomial.map (Rat.castHom ℂ)
  let product := (1 - FoulkesBlockFourProof.XQ) *
    FoulkesBlockFourProof.gaussian (b - 1) 2 * FoulkesBlockFourProof.gaussian (b + 2) b
  -- Corollary 6, step 2. Theorem 1 at a = 4 uses the same Specht and
  -- induced modules. Its shape bound follows from r ≤ 2b - 1.
  have hbound : 2 * r + 2 ≤ 4 * b := by omega
  have hm := GaussianProductMultiplicity 4 b r (by decide) hb hr hbound
  change (m : ℂ) =
    ((1 - (Polynomial.X : Polynomial ℂ)) * toComplex (FoulkesBlockFourProof.gaussian (b - 1) 2) *
      toComplex (FoulkesBlockFourProof.gaussian (4 + b - 2) b)).coeff (r - 2) at hm
  rw [show 4 + b - 2 = b + 2 by omega] at hm
  -- Base change commutes with coefficient extraction, so the count can
  -- be computed in ℚ[X] and transported to the complex dimension formula.
  have hmap : (toComplex product).coeff (r - 2) = (pairs.card : ℂ) := by
    change (Polynomial.map (Rat.castHom ℂ) product).coeff (r - 2) = _
    rw [Polynomial.coeff_map]
    have hc : product.coeff (r - 2) = (pairs.card : ℚ) :=
      FoulkesBlockFourProof.product_coeff b r hb hr hupper
    rw [hc, map_natCast]
  calc
    (m : ℂ) = (toComplex product).coeff (r - 2) := by
      simpa only [toComplex, product, Polynomial.map_mul, Polynomial.map_sub,
        Polynomial.map_one, Polynomial.map_X] using hm
    _ = (pairs.card : ℂ) := hmap

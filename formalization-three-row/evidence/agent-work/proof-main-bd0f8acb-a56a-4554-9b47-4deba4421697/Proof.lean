by
  intro a b ha hb N G reindex H F χ σ inst
  let _ : DecidableEq σ := Classical.decEq σ
  classical
  -- Alphabeta Math's trivial-induction steps 1.1–3.1 descend to left
  -- cosets and prove equivariance. Step 4.1 packages the isomorphism.
  -- The registered supplier realizes these steps in the finite coinvariant
  -- model. FoulkesPermutationModule identifies its coset representation with
  -- the block-partition representation. Here the coset model gives the
  -- fixed-point count directly and lets quotient induction move the first
  -- component to the coset of the standard partition.
  obtain ⟨iso⟩ := TrivialInductionCosetPermutation G H
  have hχ (p : G) : (χ : G → ℂ) p =
      (Nat.card {q : G ⧸ H // p • q = q} : ℂ) := by
    let R := Representation.ofMulAction ℂ G (G ⧸ H)
    change F.character p = _
    rw [congrFun (FDRep.char_iso iso) p, ← FDRep.character_ρ,
      congrFun (Representation.char_iso (FDRep.ofShrinkEquiv R)) p]
    exact TauCeti.char_ofMulAction ℂ (G ⧸ H) p
  -- The all-alphabet Schur-sum theorem supplies the cycle average even for
  -- Fin 3, where the degree exceeds the alphabet size. Compare at arbitrary
  -- content d using TauCeti's fixed-colouring coefficient theorem.
  rw [show (∑ shape : Nat.Partition N,
      TauCeti.ClassFunction.characterPairing
        (TauCeti.ClassFunction.ofFDRep (TauCeti.spechtModuleℂ shape)) χ •
        TauCeti.schurPoly σ ℂ shape) =
      (N.factorial : ℂ)⁻¹ •
        ∑ p : G, (χ : G → ℂ) p • MvPolynomial.psumPart σ ℂ p.partition
      from TauCeti.sum_characterPairing_smul_schurPoly σ χ]
  ext d
  let X := {f : Fin N → σ // (Finset.univ.val.map f).toFinsupp = d}
  let _ := foulkesColourAction (L := Fin N) d
  let Y := {s : Sym (Sym σ a) b // foulkesNestedContent s = d}
  let e : Quotient (MulAction.orbitRel G ((G ⧸ H) × X)) ≃ Y :=
    (foulkesCosetOrbits (X := X) H).trans (foulkesColourOrbits reindex d)
  have hcard : Fintype.card G = N.factorial := by
    change Fintype.card (Equiv.Perm (Fin N)) = N.factorial
    simp [Fintype.card_perm]
  -- §2 passes from ordered parabolic blocks to the wreath product by
  -- forgetting column order. Here the wreath range criterion implements
  -- that step directly: match the outer multiset, then each inner multiset.
  -- Burnside counts diagonal orbits at fixed total content. This includes
  -- the outer block permutation action alongside the inner fibre actions.
  have havg : (∑ p : G, (χ : G → ℂ) p •
        (MvPolynomial.psumPart σ ℂ p.partition).coeff d) =
      (Fintype.card Y : ℂ) * (N.factorial : ℂ) := by
    calc
      _ = ∑ p : G, (Nat.card (MulAction.fixedBy ((G ⧸ H) × X) p) : ℂ) := by
        apply Finset.sum_congr rfl
        intro p _
        rw [hχ, smul_eq_mul]
        exact foulkesCycleCoefficient H d p
      _ = _ := by
        rw [← hcard]
        exact foulkesBurnside e
  -- The article's §5 defect concerns the 18 March 2020 NSF preprint of
  -- Dörfler–Ikenmeyer–Panova (https://par.nsf.gov/servlets/purl/10173796),
  -- Prop. 4.5 (PDF p. 10) and the propagated Prop. 4.8 (PDF p. 12).
  -- A repeated third-weight-one monomial contributes [a]_(q²) in place
  -- of the printed [a]_q. At a = b = 4 and shape (11,3,2), the six Weyl
  -- counts 14 - 10 - 9 + 5 + 4 - 3 give 1 against the printed value 3.
  -- This identity uses the nested evaluation, which counts every repeated
  -- entry with its full multiplicity before any low-third-weight formula.
  simp only [MvPolynomial.coeff_smul, MvPolynomial.coeff_sum]
  rw [havg, foulkesNestedEval]
  change (N.factorial : ℂ)⁻¹ * ((Fintype.card Y : ℂ) * (N.factorial : ℂ)) = _
  rw [mul_comm (Fintype.card Y : ℂ), ← mul_assoc,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)), one_mul]

import TauCeti.RepresentationTheory.Symmetric.FrobeniusCharacteristic
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Bialternant
import TauCeti.RepresentationTheory.Induction.Permutation
import TauCeti.RepresentationTheory.Induction.FiniteDimensional.Adjunction
import TauCeti.GroupTheory.Perm.WreathProduct.Basic
import FoulkesThreeRow.SixTermWeylExpansion
import FoulkesThreeRow.ThirdWeightPolynomials

set_option maxHeartbeats 2000000

theorem WeylAlternation : (
∀ (a b r : Nat) (_ha : 4 ≤ a) (_hb : 4 ≤ b) (hr : 2 ≤ r)
    (hbound : 2 * r + 2 ≤ a * b),
  let N := a * b
  let first := N - r - 2
  let shape : Nat.Partition N :=
    Nat.Partition.ofSums N (↑[first, r, 2] : Multiset Nat) (by
      simp only [Multiset.sum_coe, List.sum_cons, List.sum_nil, add_zero]
      dsimp only [first, N]
      omega)
  let G := Equiv.Perm (Fin N)
  let reindex : Fin b × Fin a ≃ Fin N :=
    Equiv.trans finProdFinEquiv (finCongr (Nat.mul_comm b a))
  let H : Subgroup G :=
    MonoidHom.range (MonoidHom.comp (MulEquiv.toMonoidHom (Equiv.permCongrHom reindex))
      (TauCeti.WreathProduct.imprimitiveToPerm (Equiv.Perm (Fin a)) (Fin b) (Fin a)))
  let F : FDRep Complex G :=
    TauCeti.indFDRep (S := H) (FDRep.of (Representation.trivial Complex ↥H Complex))
  let m : Nat := Module.finrank Complex (Quiver.Hom (TauCeti.spechtModuleℂ shape) F)
  let χ := TauCeti.ClassFunction.ofFDRep F
  let characteristic : MvPolynomial (Fin 3) Complex :=
    Finset.sum Finset.univ (fun μ : Nat.Partition N =>
      TauCeti.ClassFunction.characterPairing
        (TauCeti.ClassFunction.ofFDRep (TauCeti.spechtModuleℂ μ)) χ •
        TauCeti.schurPoly (Fin 3) Complex μ)
  let weight (i j k : Int) : Complex :=
    if 0 ≤ i ∧ 0 ≤ j ∧ 0 ≤ k then
      AddMonoidAlgebra.coeff characteristic
        (Finsupp.single (0 : Fin 3) (Int.toNat i) +
          Finsupp.single (1 : Fin 3) (Int.toNat j) +
          Finsupp.single (2 : Fin 3) (Int.toNat k))
    else 0
  let M (c : Int) : Polynomial Complex :=
    Finset.sum (Finset.range (N + 1)) (fun s =>
      Polynomial.monomial s (weight ((N : Int) - (s : Int) - c) (s : Int) c))
  let q : Polynomial Complex := Polynomial.X
  (m : Complex) = AddMonoidAlgebra.coeff ((1 - q) * (q * M 2 - (q + 1) * M 1 + M 0)) (r + 1)
) :=
(by
  intro a b r ha hb hr hbound N first shape G reindex H F m χ characteristic weight M q
  -- Alphabeta Math's trivial-induction steps 1.1–4.1 apply to the finite group
  -- Equiv.Perm (Fin N) and the subgroup given by the range of the imprimitive
  -- wreath action. The registered induction bridge uses the finite
  -- coinvariant model in place of covariant functions. SixTermWeylExpansion
  -- incorporates that bridge and extracts the actual Specht multiplicity.
  have hsix :
      (m : Complex) =
        weight ((N : Int) - (r : Int) - 2) r 2 -
        weight ((N : Int) - ((r : Int) - 1) - 2) ((r : Int) - 1) 2 -
        weight ((N : Int) - ((r : Int) + 1) - 1) ((r : Int) + 1) 1 +
        weight ((N : Int) - ((r : Int) - 1) - 1) ((r : Int) - 1) 1 +
        weight ((N : Int) - ((r : Int) + 1) - 0) ((r : Int) + 1) 0 -
        weight ((N : Int) - (r : Int) - 0) r 0 :=
    (SixTermWeylExpansion a b r ha hb hr hbound).2.2
  -- The 18 March 2020 Dörfler–Ikenmeyer–Panova NSF preprint assigns
  -- [a]_q to repeats in Prop. 4.5 (PDF p. 10). Equal second coordinates
  -- j contribute q^(2*j), giving [a]_(q²). At a = b = 4 and r = 3 the
  -- weights 14, 10, 9, 5, 4, 3 give multiplicity 1, while the formula
  -- propagated to Prop. 4.8 (PDF p. 12) gives 3. ThirdWeightPolynomials
  -- reads the original monomial coefficients and thus retains repeats.
  -- https://par.nsf.gov/servlets/purl/10173796
  have hweight (c : Int) (s : Nat) :
      (M c).coeff s = weight ((N : Int) - (s : Int) - c) s c := by
    have h : (if 0 ≤ (s : Int) then (M c).coeff (s : Int).toNat else 0) =
        weight ((N : Int) - (s : Int) - c) s c :=
      (ThirdWeightPolynomials a b ha hb).2 c (s : Int)
    rw [ite_eq_left (Int.natCast_nonneg s), Int.toNat_natCast] at h
    exact h
  have hprev : ((r - 1 : Nat) : Int) = (r : Int) - 1 := by omega
  have hnext : ((r + 1 : Nat) : Int) = (r : Int) + 1 := by omega
  -- The six weights in Lemma 3 use s = r - 1, r, r + 1, all in [0,N]
  -- by the reviewed bounds. ThirdWeightPolynomials proves the stronger
  -- guarded readout at all integer indices, so here only the casts need proof.
  have hcoeffs :
      (m : Complex) = (M 2).coeff r - (M 2).coeff (r - 1) -
        (M 1).coeff (r + 1) + (M 1).coeff (r - 1) +
        (M 0).coeff (r + 1) - (M 0).coeff r := by
    simp only [hweight, hprev, hnext]
    exact hsix
  -- Lemma 3 groups the six terms with q⁻¹. Clearing this shift by q
  -- moves the requested coefficient from r to r + 1 and lets the
  -- entire calculation take place in ordinary polynomials.
  have hgroup (p₂ p₁ p₀ : Polynomial Complex) :
      (1 - Polynomial.X) * (Polynomial.X * p₂ - (Polynomial.X + 1) * p₁ + p₀) =
        Polynomial.X * p₂ - Polynomial.X ^ 2 * p₂ - p₁ +
          Polynomial.X ^ 2 * p₁ + p₀ - Polynomial.X * p₀ := by
    ring
  have hshift (p : Polynomial Complex) :
      (Polynomial.X ^ 2 * p).coeff (r + 1) = p.coeff (r - 1) := by
    have hle : 2 ≤ r + 1 := by omega
    have hdiff : r + 1 - 2 = r - 1 := by omega
    rw [Polynomial.coeff_X_pow_mul', ite_eq_left hle, hdiff]
  change (m : Complex) =
    ((1 - Polynomial.X) * (Polynomial.X * M 2 - (Polynomial.X + 1) * M 1 + M 0)).coeff
      (r + 1)
  rw [hgroup]
  simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_X_mul, hshift]
  exact hcoeffs)

#print axioms WeylAlternation

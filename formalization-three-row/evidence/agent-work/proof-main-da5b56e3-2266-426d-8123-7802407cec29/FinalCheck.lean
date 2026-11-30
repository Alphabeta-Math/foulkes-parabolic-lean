import TauCeti.RepresentationTheory.Symmetric.FrobeniusCharacteristic
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Bialternant
import TauCeti.RepresentationTheory.Induction.Permutation
import TauCeti.RepresentationTheory.Induction.FiniteDimensional.Adjunction
import TauCeti.GroupTheory.Perm.WreathProduct.Basic
import FoulkesThreeRow.FoulkesFrobeniusCharacteristic

set_option maxHeartbeats 2000000

private theorem thirdWeightFiniteSumCoeff (N k : Nat) (w : Nat → Complex) :
    (Finset.sum (Finset.range (N + 1)) (fun j => Polynomial.monomial j (w j))).coeff k =
      if k < N + 1 then w k else 0 := by
  rw [← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial_apply,
    Finset.sum_ite_eq', Finset.mem_range]

theorem ThirdWeightPolynomials : (
∀ (a b : Nat), 4 ≤ a → 4 ≤ b →
  let N := a * b
  let G := Equiv.Perm (Fin N)
  let reindex : Fin b × Fin a ≃ Fin N :=
    Equiv.trans finProdFinEquiv (finCongr (Nat.mul_comm b a))
  let H : Subgroup G :=
    MonoidHom.range (MonoidHom.comp (Equiv.permCongrHom reindex).toMonoidHom
      (TauCeti.WreathProduct.imprimitiveToPerm (Equiv.Perm (Fin a)) (Fin b) (Fin a)))
  let F : FDRep Complex G :=
    TauCeti.indFDRep (S := H) (FDRep.of (Representation.trivial Complex ↥H Complex))
  let χ := TauCeti.ClassFunction.ofFDRep F
  let characteristic (σ : Type) [Fintype σ] : MvPolynomial σ Complex :=
    letI : DecidableEq σ := Classical.decEq σ
    Finset.sum Finset.univ (fun shape : Nat.Partition N =>
      TauCeti.ClassFunction.characterPairing
        (TauCeti.ClassFunction.ofFDRep (TauCeti.spechtModuleℂ shape)) χ •
        TauCeti.schurPoly σ Complex shape)
  let plethysm (σ : Type) [Fintype σ] : MvPolynomial σ Complex :=
    letI : DecidableEq σ := Classical.decEq σ
    MvPolynomial.eval₂ MvPolynomial.C
      (fun t : Sym σ a =>
        Multiset.prod (Multiset.map (MvPolynomial.X : σ → MvPolynomial σ Complex)
          (Sym.toMultiset t)))
      (MvPolynomial.hsymm (Sym σ a) Complex b)
  let monomialWeight (c s : Int) : Complex :=
    let i := (N : Int) - s - c
    if 0 ≤ i ∧ 0 ≤ s ∧ 0 ≤ c then
      AddMonoidAlgebra.coeff (characteristic (Fin 3))
        (Finsupp.single (0 : Fin 3) i.toNat +
          Finsupp.single (1 : Fin 3) s.toNat + Finsupp.single (2 : Fin 3) c.toNat)
    else 0
  let thirdWeight (c : Int) : Polynomial Complex :=
    Finset.sum (Finset.range (N + 1)) (fun s =>
      Polynomial.monomial s (monomialWeight c (s : Int)))
  (∀ (σ : Type) [Fintype σ], characteristic σ = plethysm σ) ∧
    ∀ (c s : Int),
      (if 0 ≤ s then AddMonoidAlgebra.coeff (thirdWeight c) s.toNat else 0) = monomialWeight c s
) :=
(by
  intro a b ha hb N G reindex H F χ characteristic plethysm monomialWeight thirdWeight
  constructor
  · intro σ inst
    -- Alphabeta Math's trivial-induction theorem, steps 1.1–4.1, identifies
    -- the induced trivial representation with the left-coset permutation
    -- representation. Here G is finite and H is the wreath action's range.
    -- The registered characteristic theorem already uses that identification
    -- in the finite coinvariant model and proves the equality for every
    -- finite alphabet, including Fin 3.
    exact FoulkesFrobeniusCharacteristic a b ha hb σ
  · intro c s
    -- In §2 the series is indexed by integers. The sign guards justify
    -- keeping just the degrees in range (N + 1): if s > N and c ≥ 0,
    -- then the first exponent N - s - c is negative.
    -- In the 18 March 2020 Dörfler–Ikenmeyer–Panova NSF preprint
    -- (https://par.nsf.gov/servlets/purl/10173796), Prop. 4.5 (PDF p. 10)
    -- counts repeated third-weight-one monomials with [a]_q. A repeated
    -- middle exponent j contributes q^(2*j), giving [a]_(q^2).
    -- At a = b = 4 and shape (11,3,2) the six weights 14,10,9,5,4,3
    -- give 1, whereas the propagated formula in Prop. 4.8 (PDF p. 12)
    -- gives 3. The proof uses the original multivariable coefficient
    -- throughout, so repeat multiplicities are retained.
    by_cases hs : 0 ≤ s
    · rw [ite_eq_left hs]
      change (Finset.sum (Finset.range (N + 1)) (fun j =>
        Polynomial.monomial j (monomialWeight c (j : Int)))).coeff s.toNat =
          monomialWeight c s
      have hCast : (s.toNat : Int) = s := Int.toNat_of_nonneg hs
      rw [thirdWeightFiniteSumCoeff, hCast]
      by_cases hRange : s.toNat < N + 1
      · rw [ite_eq_left hRange]
      · rw [ite_eq_right hRange]
        have hGuard : ¬ (0 ≤ (N : Int) - s - c ∧ 0 ≤ s ∧ 0 ≤ c) := by
          intro ⟨hi, _, hc⟩
          omega
        simp only [monomialWeight, ite_eq_right hGuard]
    · have hGuard : ¬ (0 ≤ (N : Int) - s - c ∧ 0 ≤ s ∧ 0 ≤ c) :=
        fun h => hs h.2.1
      simp only [ite_eq_right hs, monomialWeight, ite_eq_right hGuard])

#print axioms FoulkesFrobeniusCharacteristic
#print axioms ThirdWeightPolynomials

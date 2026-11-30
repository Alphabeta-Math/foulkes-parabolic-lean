import FoulkesThreeRow.FoulkesFrobeniusCharacteristic
import TauCeti.RepresentationTheory.Symmetric.FrobeniusCharacteristic
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Bialternant
import TauCeti.RepresentationTheory.Induction.Permutation
import TauCeti.RepresentationTheory.Induction.FiniteDimensional.Adjunction
import TauCeti.GroupTheory.Perm.WreathProduct.Basic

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
(
by
  intro a b ha hb N G reindex H F χ characteristic plethysm monomialWeight thirdWeight
  constructor
  · intro σ inst
    exact FoulkesFrobeniusCharacteristic a b ha hb σ
  · intro c s
    change (if 0 ≤ s then (thirdWeight c).coeff s.toNat else 0) = monomialWeight c s
    by_cases hs : 0 ≤ s
    · rw [if_pos hs]
      change (Finset.sum (Finset.range (N + 1)) (fun j =>
        Polynomial.monomial j (monomialWeight c (j : Int)))).coeff s.toNat =
          monomialWeight c s
      rw [thirdWeightFiniteSumCoeff, Int.toNat_of_nonneg hs]
      by_cases hRange : s.toNat < N + 1
      · rw [if_pos hRange]
      · rw [if_neg hRange]
        have hCast : (s.toNat : Int) = s := Int.toNat_of_nonneg hs
        have hGuard : ¬ (0 ≤ (N : Int) - s - c ∧ 0 ≤ s ∧ 0 ≤ c) := by
          intro ⟨hi, _, hc⟩
          omega
        simp only [monomialWeight, if_neg hGuard]
    · have hGuard : ¬ (0 ≤ (N : Int) - s - c ∧ 0 ≤ s ∧ 0 ≤ c) :=
        fun h => hs h.2.1
      simp only [if_neg hs, monomialWeight, if_neg hGuard]
)

#print axioms ThirdWeightPolynomials

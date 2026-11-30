import TauCeti.RepresentationTheory.Symmetric.FrobeniusCharacteristic
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Bialternant
import TauCeti.RepresentationTheory.Induction.Permutation
import TauCeti.RepresentationTheory.Induction.FiniteDimensional.Adjunction
import TauCeti.GroupTheory.Perm.WreathProduct.Basic
import FoulkesThreeRow.WeylAlternation
import FoulkesThreeRow.GaussianSimplification

set_option maxHeartbeats 2000000

theorem GaussianProductMultiplicity : (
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
  let gaussianInt : Nat → Nat → Polynomial Int :=
    Nat.rec (motive := fun _ => Nat → Polynomial Int)
      (fun
        | 0 => 1
        | _ + 1 => 0)
      (fun _ previous => fun
        | 0 => 1
        | k + 1 => previous k + (Polynomial.X : Polynomial Int) ^ (k + 1) * previous (k + 1))
  let gaussian : Nat → Nat → Polynomial Rat :=
    fun u v => Polynomial.map (Int.castRingHom Rat) (gaussianInt u v)
  let toComplex := Polynomial.map (Rat.castHom Complex)
  let q : Polynomial Complex := Polynomial.X
  (m : Complex) =
    AddMonoidAlgebra.coeff
      ((1 - q) * toComplex (gaussian (b - 1) 2) * toComplex (gaussian (a + b - 2) b))
      (r - 2)
) :=
(by
  intro a b r ha hb hr hbound N first shape G reindex H F m
    gaussianInt gaussian toComplex q
  let p₁ := toComplex (gaussian (b - 1) 2)
  let p₂ := toComplex (gaussian (a + b - 2) b)
  -- Specialize Lemma 4's characteristic to Fin 3. Both suppliers reduce
  -- to the same finite range, negative-exponent guard and monomial weights.
  let χ := TauCeti.ClassFunction.ofFDRep F
  let characteristic : MvPolynomial (Fin 3) Complex :=
    Finset.sum Finset.univ (fun μ : Nat.Partition N =>
      TauCeti.ClassFunction.characterPairing
        (TauCeti.ClassFunction.ofFDRep (TauCeti.spechtModuleℂ μ)) χ •
        TauCeti.schurPoly (Fin 3) Complex μ)
  let M (c : Int) : Polynomial Complex :=
    Finset.sum (Finset.range (N + 1)) (fun s =>
      let i := (N : Int) - (s : Int) - c
      Polynomial.monomial s
        (if 0 ≤ i ∧ 0 ≤ (s : Int) ∧ 0 ≤ c then
          AddMonoidAlgebra.coeff characteristic
            (Finsupp.single (0 : Fin 3) i.toNat +
              Finsupp.single (1 : Fin 3) s +
              Finsupp.single (2 : Fin 3) c.toNat)
        else 0))
  let bracket := q * M 2 - (q + 1) * M 1 + M 0
  -- Xiao, Theorem 1, combines Lemmas 3 and 4 at the same a, b, r.
  -- Lemma 3 computes the dimension of Hom from the Specht module to F.
  -- Both reviewed suppliers clear the q⁻¹ in the English bracket by q.
  -- Thus Lemma 3 reads degree r + 1, and Lemma 4 supplies q³.
  have hW : (m : Complex) = ((1 - q) * bracket).coeff (r + 1) :=
    WeylAlternation a b r ha hb hr hbound
  -- Lemma 4 uses the corrected weights from Lemma 2. In the 18 March 2020
  -- Dörfler–Ikenmeyer–Panova preprint, Prop. 4.5 (PDF p. 10) uses [a]_q
  -- for repeats. Equal second coordinates j contribute q^(2*j), so the
  -- factor is [a]_(q²). At a = b = 4 and r = 3, the six weights give
  -- 14 - 10 - 9 + 5 + 4 - 3 = 1, versus 3 from Prop. 4.8 (PDF p. 12).
  -- The corrected unordered-pair count is incorporated in the supplier.
  -- https://par.nsf.gov/servlets/purl/10173796
  have hG : bracket = q ^ 3 * p₁ * p₂ :=
    GaussianSimplification a b ha hb
  have hproduct :
      (m : Complex) =
        ((1 - Polynomial.X) * (Polynomial.X ^ 3 * p₁ * p₂)).coeff (r + 1) := by
    rw [hG] at hW
    exact hW
  have hfactor (p₁ p₂ : Polynomial Complex) :
      (1 - Polynomial.X) * (Polynomial.X ^ 3 * p₁ * p₂) =
        Polynomial.X ^ 3 * ((1 - Polynomial.X) * p₁ * p₂) := by
    ac_rfl
  -- The reviewed bound 2 ≤ r permits the shift by three powers of X.
  have hle : 3 ≤ r + 1 := by omega
  have hdegree : r + 1 - 3 = r - 2 := by omega
  rw [hfactor, Polynomial.coeff_X_pow_mul', ite_eq_left hle, hdegree] at hproduct
  exact hproduct)

#print axioms GaussianProductMultiplicity

import TauCeti.RepresentationTheory.Symmetric.FrobeniusCharacteristic
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Bialternant
import TauCeti.RepresentationTheory.Induction.Permutation
import TauCeti.RepresentationTheory.Induction.FiniteDimensional.Adjunction
import TauCeti.GroupTheory.Perm.WreathProduct.Basic
import FoulkesThreeRow.GaussianRationalIdentities
import FoulkesThreeRow.LowThirdWeightFormulas

set_option maxHeartbeats 2000000

theorem GaussianSimplification : (
∀ (a b : Nat), 4 ≤ a → 4 ≤ b →
  let N := a * b
  let G := Equiv.Perm (Fin N)
  let reindex : Fin b × Fin a ≃ Fin N :=
    Equiv.trans finProdFinEquiv (finCongr (Nat.mul_comm b a))
  let H : Subgroup G :=
    MonoidHom.range (MonoidHom.comp (MulEquiv.toMonoidHom (Equiv.permCongrHom reindex))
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
  let monomialWeight (c s : Int) : Complex :=
    let i := (N : Int) - s - c
    if 0 ≤ i ∧ 0 ≤ s ∧ 0 ≤ c then
      AddMonoidAlgebra.coeff (characteristic (Fin 3))
        (Finsupp.single (0 : Fin 3) (Int.toNat i) +
          Finsupp.single (1 : Fin 3) (Int.toNat s) + Finsupp.single (2 : Fin 3) (Int.toNat c))
    else 0
  let thirdWeight (c : Int) : Polynomial Complex :=
    Finset.sum (Finset.range (N + 1)) (fun s =>
      Polynomial.monomial s (monomialWeight c (s : Int)))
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
  q * thirdWeight 2 - (q + 1) * thirdWeight 1 + thirdWeight 0 =
    q ^ 3 * toComplex (gaussian (b - 1) 2) * toComplex (gaussian (a + b - 2) b)
) :=
(by
  classical
  intro a b ha hb N G reindex H F χ characteristic monomialWeight thirdWeight
    gaussianInt gaussian toComplex q
  let XQ : Polynomial Rat := Polynomial.X
  let qInteger (n : Nat) : Polynomial Rat :=
    Finset.sum (Finset.range n) (fun j => XQ ^ j)
  let P (n : Nat) : Polynomial Rat := gaussian (a + n) n
  let m₀ := P b
  let m₁ := qInteger a * P (b - 1)
  let m₂ := qInteger (a - 1) * P (b - 1) + gaussian (a + 1) 2 * P (b - 2)
  let g₁ := gaussian (b - 1) 2
  let g₂ := gaussian (a + b - 2) b

  -- Lemma 2 supplies the three weight polynomials of the actual Foulkes characteristic.
  -- In the 18 March 2020 NSF copy of Dörfler–Ikenmeyer–Panova, Proposition 4.5
  -- (PDF p. 10) uses [a]_q for the repeated third-weight-one contribution.
  -- A repeated second coordinate j gives q^(2*j), hence [a]_(q²). At a=b=4
  -- the six terms 14−10−9+5+4−3 give 1 for (11,3,2), versus 3 from the
  -- propagated formula in Proposition 4.8 (PDF p. 12). Lemma 2 uses the
  -- corrected unordered-pair count. https://par.nsf.gov/servlets/purl/10173796
  obtain ⟨h₀, h₁, h₂⟩ :
      thirdWeight 0 = toComplex m₀ ∧ thirdWeight 1 = toComplex m₁ ∧
        thirdWeight 2 = toComplex m₂ :=
    LowThirdWeightFormulas a b ha hb

  let K := FractionRing (Polynomial Rat)
  let embed := algebraMap (Polynomial Rat) K
  let qK := embed XQ
  -- Lemma 4, steps 1–5 (q-integer reduction, Gaussian ratios, bracket,
  -- common numerator and factor matching), are checked in this supplier.
  have hRat : embed m₂ - (1 + qK⁻¹) * embed m₁ + qK⁻¹ * embed m₀ =
      embed (XQ ^ 2 * g₁ * g₂) :=
    GaussianRationalIdentities a b ha hb

  -- Lemma 4 concludes in Q(q). The reviewed endpoint clears q⁻¹ and
  -- states an equality in C[q], so first descend the cleared equality to Q[q].
  have hinj : Function.Injective embed := IsFractionRing.injective (Polynomial Rat) K
  have hqK : qK ≠ 0 := by
    intro h
    apply Polynomial.X_ne_zero (R := Rat)
    exact hinj (h.trans (map_zero embed).symm)
  have hqFactor : qK * (1 + qK⁻¹) = qK + 1 := by
    rw [mul_add, mul_one, mul_inv_cancel₀ hqK]
  have hPoly : XQ * m₂ - (XQ + 1) * m₁ + m₀ = XQ ^ 3 * g₁ * g₂ := by
    apply hinj
    simp only [map_add, map_sub, map_mul, map_one, map_pow]
    change qK * embed m₂ - (qK + 1) * embed m₁ + embed m₀ =
      qK ^ 3 * embed g₁ * embed g₂
    calc
      _ = qK * (embed m₂ - (1 + qK⁻¹) * embed m₁ + qK⁻¹ * embed m₀) := by
        rw [mul_add, mul_sub, ← mul_assoc qK (1 + qK⁻¹), hqFactor,
          ← mul_assoc qK qK⁻¹, mul_inv_cancel₀ hqK, one_mul]
      _ = qK * embed (XQ ^ 2 * g₁ * g₂) := congrArg (fun z : K => qK * z) hRat
      _ = _ := by
        simp only [map_mul, map_pow, ← mul_assoc]
        change ((qK * qK ^ 2) * embed g₁) * embed g₂ = _
        rw [← pow_succ']

  -- Base change preserves X and the polynomial operations.
  let mapQ := Polynomial.mapRingHom (Rat.castHom Complex)
  have hMap (p : Polynomial Rat) : mapQ p = toComplex p :=
    congrFun (Polynomial.coe_mapRingHom (Rat.castHom Complex)) p
  have hMapX : mapQ XQ = q := Polynomial.map_X _
  have hComplex :
      q * toComplex m₂ - (q + 1) * toComplex m₁ + toComplex m₀ =
        q ^ 3 * toComplex g₁ * toComplex g₂ := by
    have hm := congrArg (fun p : Polynomial Rat => mapQ p) hPoly
    simp only [map_add, map_sub, map_mul, map_one, map_pow, hMapX] at hm
    simpa only [hMap] using hm
  change q * thirdWeight 2 - (q + 1) * thirdWeight 1 + thirdWeight 0 =
    q ^ 3 * toComplex g₁ * toComplex g₂
  rw [h₂, h₁, h₀]
  exact hComplex)

#print axioms GaussianSimplification

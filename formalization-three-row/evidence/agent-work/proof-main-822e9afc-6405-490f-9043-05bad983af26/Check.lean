import TauCeti.RepresentationTheory.Symmetric.FrobeniusCharacteristic
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Bialternant
import TauCeti.RepresentationTheory.Induction.Permutation
import TauCeti.RepresentationTheory.Induction.FiniteDimensional.Adjunction
import TauCeti.GroupTheory.Perm.WreathProduct.Basic
import FoulkesThreeRow.FoulkesPermutationModule
import FoulkesThreeRow.ThirdWeightPolynomials
import FoulkesThreeRow.ThreeVariableSchurSpecialization

set_option maxHeartbeats 2000000

private noncomputable def threeRowWeylExponents (x y z : Nat) : Fin 3 →₀ Nat :=
  Finsupp.single (0 : Fin 3) x + Finsupp.single (1 : Fin 3) y +
    Finsupp.single (2 : Fin 3) z

private theorem threeRowWeylExponents_apply (x y z : Nat) (i : Fin 3) :
    threeRowWeylExponents x y z i = (![x, y, z] : Fin 3 → Nat) i := by
  fin_cases i <;> simp [threeRowWeylExponents]

private theorem threeRowWeylPartition {N x y : Nat} (hy : 2 ≤ y) (hxy : y ≤ x)
    (hsum : (↑[x, y, 2] : Multiset Nat).sum = N) :
    let μ := Nat.Partition.ofSums N (↑[x, y, 2] : Multiset Nat) hsum
    (YoungDiagram.ofPartition μ).colLen 0 ≤ 3 ∧
      ∀ i : Fin 3, (YoungDiagram.ofPartition μ).betaNumber 3 i =
        threeRowWeylExponents (x + 2) (y + 1) 2 i := by
  intro μ
  have hx : x ≠ 0 := by omega
  have hy' : y ≠ 0 := by omega
  have hparts : μ.parts = (↑[x, y, 2] : Multiset Nat) := by
    change (↑[x, y, 2] : Multiset Nat).filter (fun i => i ≠ 0) = _
    simp [hx, hy']
  have hsort : μ.parts.sort (· ≥ ·) = [x, y, 2] := by
    rw [hparts, Multiset.coe_sort]
    exact List.mergeSort_eq_self (· ≥ ·) (by simp [hxy, hy, hy.trans hxy])
  constructor
  · rw [YoungDiagram.colLen_zero_ofPartition, hparts]
    simp
  · intro i
    rw [YoungDiagram.betaNumber_def, YoungDiagram.rowLen_ofPartition, hsort,
      threeRowWeylExponents_apply]
    fin_cases i <;> rfl

private theorem threeRowWeylExtract {N : Nat} (target : Nat.Partition N)
    (htarget : (YoungDiagram.ofPartition target).colLen 0 ≤ 3) (d : Fin 3 →₀ Nat)
    (hd : ∀ i : Fin 3, (YoungDiagram.ofPartition target).betaNumber 3 i = d i)
    (c : Nat.Partition N → Complex) :
    ((∑ μ : Nat.Partition N, c μ • TauCeti.schurPoly (Fin 3) Complex μ) *
      TauCeti.alternant (Fin 3) Complex (fun i => 2 - i.val)).coeff d = c target := by
  classical
  have hcoeff (μ : Nat.Partition N) :
      (TauCeti.schurPoly (Fin 3) Complex μ *
        TauCeti.alternant (Fin 3) Complex (fun i => 2 - i.val)).coeff d =
        if μ = target then 1 else 0 := by
    by_cases hμ : (YoungDiagram.ofPartition μ).colLen 0 ≤ 3
    · rw [TauCeti.schurPoly_eq_rename, TauCeti.rename_diagramSchurPoly,
        TauCeti.diagramSchurPoly_mul_alternant 3 _ hμ, TauCeti.coeff_alternant]
      have hmatch (σ : Equiv.Perm (Fin 3)) :
          (⇑d ∘ ⇑σ = fun i : Fin 3 => (YoungDiagram.ofPartition μ).betaNumber 3 i) ↔
            μ = target ∧ σ = 1 := by
        constructor
        · intro h
          have hσ : StrictMono (σ : Fin 3 → Fin 3) := by
            intro i j hij
            have hlt := (YoungDiagram.ofPartition μ).strictAnti_betaNumber 3 hij
            change (YoungDiagram.ofPartition μ).betaNumber 3 j <
              (YoungDiagram.ofPartition μ).betaNumber 3 i at hlt
            rw [← congrFun h i, ← congrFun h j] at hlt
            exact ((YoungDiagram.ofPartition target).strictAnti_betaNumber 3).lt_iff_gt.mp
              (by simpa only [Function.comp_apply, hd] using hlt)
          have hσ' : σ = 1 := Equiv.ext (congrFun hσ.eq_id)
          subst σ
          refine ⟨YoungDiagram.ofPartition_injective
            (YoungDiagram.eq_of_betaNumber_eq hμ htarget ?_), rfl⟩
          intro j hj
          exact (congrFun h (⟨j, hj⟩ : Fin 3)).symm.trans (hd ⟨j, hj⟩).symm
        · rintro ⟨rfl, rfl⟩
          exact funext fun i => (hd i).symm
      simp only [hmatch]
      by_cases heq : μ = target
      · have hone : Finset.univ.filter (fun σ : Equiv.Perm (Fin 3) => σ = 1) = {1} := by
          ext σ
          simp
        simp [heq, hone]
      · simp [heq]
    · have hcard : Fintype.card (Fin 3) < μ.parts.card := by
        rw [← YoungDiagram.colLen_zero_ofPartition, Fintype.card_fin]
        exact Nat.lt_of_not_ge hμ
      have hne : μ ≠ target := fun h => hμ (h.symm ▸ htarget)
      rw [TauCeti.schurPoly_eq_zero_of_card_lt μ hcard, zero_mul]
      simp [hne]
  rw [Finset.sum_mul, MvPolynomial.coeff_sum]
  simp_rw [smul_mul_assoc, MvPolynomial.coeff_smul, hcoeff, smul_eq_mul, mul_ite, mul_one,
    mul_zero]
  simp

private def threeRowWeylShift (σ : Equiv.Perm (Fin 3)) (i : Fin 3) : Int :=
  (σ i).val - (i.val : Int)

private noncomputable def threeRowWeylWeight (p : MvPolynomial (Fin 3) Complex)
    (i j k : Int) : Complex :=
  if 0 ≤ i ∧ 0 ≤ j ∧ 0 ≤ k then
    p.coeff (threeRowWeylExponents i.toNat j.toNat k.toNat)
  else 0

private theorem threeRowWeylShiftedCoeff (p : MvPolynomial (Fin 3) Complex)
    {x y : Nat} (hx : 2 ≤ x) (hy : 2 ≤ y) :
    (p * TauCeti.alternant (Fin 3) Complex (fun i => 2 - i.val)).coeff
        (threeRowWeylExponents (x + 2) (y + 1) 2) =
      ∑ σ : Equiv.Perm (Fin 3), ((Equiv.Perm.sign σ : Int) : Complex) *
        threeRowWeylWeight p ((x : Int) + threeRowWeylShift σ 0)
          ((y : Int) + threeRowWeylShift σ 1) (2 + threeRowWeylShift σ 2) := by
  classical
  rw [TauCeti.alternant_eq_sum, Finset.mul_sum, MvPolynomial.coeff_sum]
  -- Invert the Leibniz permutation to read its exponent at a fixed variable.
  rw [← Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin 3)))
    (fun σ => (p * (Equiv.Perm.sign σ • ∏ i : Fin 3,
      (MvPolynomial.X (σ i) : MvPolynomial (Fin 3) Complex) ^ (2 - i.val))).coeff
      (threeRowWeylExponents (x + 2) (y + 1) 2))]
  refine Finset.sum_congr rfl fun σ _ => ?_
  change (p * (Equiv.Perm.sign σ⁻¹ • ∏ i : Fin 3,
    (MvPolynomial.X (σ⁻¹ i) : MvPolynomial (Fin 3) Complex) ^ (2 - i.val))).coeff
    (threeRowWeylExponents (x + 2) (y + 1) 2) = _
  let e : Fin 3 → Nat := fun i => 2 - (σ i).val
  let s : Fin 3 →₀ Nat := Finsupp.equivFunOnFinite.symm e
  have hs (i : Fin 3) : s i = e i := by simp [s]
  have hprod : ∏ i : Fin 3, (MvPolynomial.X (σ⁻¹ i) : MvPolynomial (Fin 3) Complex) ^
      (2 - i.val) = ∏ i : Fin 3, (MvPolynomial.X i : MvPolynomial (Fin 3) Complex) ^ e i := by
    rw [← Equiv.prod_comp σ.symm
      (fun i => (MvPolynomial.X i : MvPolynomial (Fin 3) Complex) ^ e i)]
    simp [e]
  have hmono : ∏ i : Fin 3, (MvPolynomial.X i : MvPolynomial (Fin 3) Complex) ^ e i =
      MvPolynomial.monomial s 1 := by
    rw [MvPolynomial.prod_X_pow]
    have h : Finsupp.indicator (Finset.univ : Finset (Fin 3)) (fun i _ => e i) = s := by
      ext i
      simp [hs]
    rw [h]
  rw [hprod, hmono, Units.smul_def, MvPolynomial.smul_monomial, zsmul_one,
    MvPolynomial.coeff_mul_monomial']
  have hval (i : Fin 3) : (σ i).val ≤ 2 := by
    have := (σ i).isLt
    omega
  have hguard : s ≤ threeRowWeylExponents (x + 2) (y + 1) 2 := by
    intro i
    rw [hs, threeRowWeylExponents_apply]
    have he : e i ≤ 2 := Nat.sub_le _ _
    fin_cases i <;> simp at * <;> omega
  have hnonneg : 0 ≤ (x : Int) + threeRowWeylShift σ 0 ∧
      0 ≤ (y : Int) + threeRowWeylShift σ 1 ∧ 0 ≤ 2 + threeRowWeylShift σ 2 := by
    simp only [threeRowWeylShift]
    change 0 ≤ (x : Int) + ((σ 0).val - 0) ∧
      0 ≤ (y : Int) + ((σ 1).val - 1) ∧ 0 ≤ 2 + ((σ 2).val - (2 : Int))
    omega
  rw [ite_eq_left hguard, threeRowWeylWeight, ite_eq_left hnonneg, Equiv.Perm.sign_inv]
  have hsub : threeRowWeylExponents (x + 2) (y + 1) 2 - s =
      threeRowWeylExponents ((x : Int) + threeRowWeylShift σ 0).toNat
        ((y : Int) + threeRowWeylShift σ 1).toNat (2 + threeRowWeylShift σ 2).toNat := by
    ext i
    rw [Finsupp.tsub_apply, hs, threeRowWeylExponents_apply, threeRowWeylExponents_apply]
    fin_cases i
    · have := hval 0
      change x + 2 - (2 - (σ 0).val) = ((x : Int) + ((σ 0).val - 0)).toNat
      omega
    · have := hval 1
      change y + 1 - (2 - (σ 1).val) = ((y : Int) + ((σ 1).val - 1)).toNat
      omega
    · have := hval 2
      change 2 - (2 - (σ 2).val) = (2 + ((σ 2).val - (2 : Int))).toNat
      omega
  rw [hsub, mul_comm]

private def threeRowWeylSwap01 : Equiv.Perm (Fin 3) := Equiv.swap 0 1
private def threeRowWeylSwap12 : Equiv.Perm (Fin 3) := Equiv.swap 1 2
private def threeRowWeylSwap02 : Equiv.Perm (Fin 3) := Equiv.swap 0 2

private theorem threeRowWeylPermSum (f : Equiv.Perm (Fin 3) → Complex) :
    ∑ σ : Equiv.Perm (Fin 3), f σ =
      f 1 + f threeRowWeylSwap01 + f threeRowWeylSwap12 +
        f (threeRowWeylSwap12 * threeRowWeylSwap01) +
        f (threeRowWeylSwap01 * threeRowWeylSwap12) + f threeRowWeylSwap02 := by
  let ps := [1, threeRowWeylSwap01, threeRowWeylSwap12,
    threeRowWeylSwap12 * threeRowWeylSwap01, threeRowWeylSwap01 * threeRowWeylSwap12,
    threeRowWeylSwap02]
  have hnodup : ps.Nodup := by decide +revert
  let s : Finset (Equiv.Perm (Fin 3)) := ⟨↑ps, hnodup⟩
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 3))) = s := by
    apply (Finset.eq_of_subset_of_card_le (Finset.subset_univ s) _).symm
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    decide +revert
  rw [huniv]
  change (Multiset.map f (↑ps : Multiset (Equiv.Perm (Fin 3)))).sum = _
  simp only [ps, Multiset.map_coe, Multiset.sum_coe, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero]
  ac_rfl

private theorem threeRowWeylSixWeights (w : Int → Int → Int → Complex)
    (N x y : Nat) (hsum : x + y + 2 = N) :
    let M (c s : Int) := w ((N : Int) - s - c) s c
    (∑ σ : Equiv.Perm (Fin 3), ((Equiv.Perm.sign σ : Int) : Complex) *
      w ((x : Int) + threeRowWeylShift σ 0) ((y : Int) + threeRowWeylShift σ 1)
        (2 + threeRowWeylShift σ 2)) =
      M 2 y - M 2 ((y : Int) - 1) - M 1 ((y : Int) + 1) +
        M 1 ((y : Int) - 1) + M 0 ((y : Int) + 1) - M 0 y := by
  intro M
  rw [threeRowWeylPermSum]
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  -- The signs come from zero, one, or two transpositions.
  simp only [threeRowWeylSwap01, threeRowWeylSwap12, threeRowWeylSwap02,
    Equiv.Perm.sign_mul, Equiv.Perm.sign_swap h01, Equiv.Perm.sign_swap h12,
    Equiv.Perm.sign_swap h02, neg_mul_neg, one_mul, map_one, Units.val_one,
    Units.val_neg, Int.cast_neg, Int.cast_one, neg_one_mul]
  change w ((x : Int) + 0) ((y : Int) + 0) (2 + 0) +
      -w ((x : Int) + 1) ((y : Int) + (-1)) (2 + 0) +
      -w ((x : Int) + 0) ((y : Int) + 1) (2 + (-1)) +
      w ((x : Int) + 2) ((y : Int) + (-1)) (2 + (-1)) +
      w ((x : Int) + 1) ((y : Int) + 1) (2 + (-2)) +
      -w ((x : Int) + 2) ((y : Int) + 0) (2 + (-2)) = _
  have h0 : w ((x : Int) + 0) ((y : Int) + 0) (2 + 0) = M 2 y := by
    dsimp only [M]
    (congr 1; omega)
  have h1 : w ((x : Int) + 1) ((y : Int) + (-1)) (2 + 0) = M 2 ((y : Int) - 1) := by
    dsimp only [M]
    (congr 1; omega)
  have h2 : w ((x : Int) + 0) ((y : Int) + 1) (2 + (-1)) = M 1 ((y : Int) + 1) := by
    dsimp only [M]
    (congr 1; omega)
  have h3 : w ((x : Int) + 2) ((y : Int) + (-1)) (2 + (-1)) = M 1 ((y : Int) - 1) := by
    dsimp only [M]
    (congr 1; omega)
  have h4 : w ((x : Int) + 1) ((y : Int) + 1) (2 + (-2)) = M 0 ((y : Int) + 1) := by
    dsimp only [M]
    (congr 1; omega)
  have h5 : w ((x : Int) + 2) ((y : Int) + 0) (2 + (-2)) = M 0 y := by
    dsimp only [M]
    (congr 1; omega)
  rw [h0, h1, h2, h3, h4, h5]
  simp only [sub_eq_add_neg]

theorem SixTermWeylExpansion : (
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
  let exponents (i j k : Nat) : Fin 3 →₀ Nat :=
    Finsupp.single (0 : Fin 3) i + Finsupp.single (1 : Fin 3) j + Finsupp.single (2 : Fin 3) k
  let weight (i j k : Int) : Complex :=
    if 0 ≤ i ∧ 0 ≤ j ∧ 0 ≤ k then
      AddMonoidAlgebra.coeff characteristic (exponents (Int.toNat i) (Int.toNat j) (Int.toNat k))
    else 0
  let M (c s : Int) : Complex := weight ((N : Int) - s - c) s c
  let alternantCoeff : Complex :=
    AddMonoidAlgebra.coeff
      (characteristic * TauCeti.alternant (Fin 3) Complex (fun i => 2 - Fin.val i))
      (exponents (first + 2) (r + 1) 2)
  let shift (σ : Equiv.Perm (Fin 3)) (i : Fin 3) : Int :=
    (Fin.val (σ i) : Int) - (Fin.val i : Int)
  let signedWeights : Complex :=
    Finset.sum Finset.univ (fun σ : Equiv.Perm (Fin 3) =>
      ((Equiv.Perm.sign σ : Int) : Complex) *
        weight ((first : Int) + shift σ 0) ((r : Int) + shift σ 1) (2 + shift σ 2))
  (m : Complex) = alternantCoeff ∧
    alternantCoeff = signedWeights ∧
    (m : Complex) =
      M 2 (r : Int) - M 2 ((r : Int) - 1) - M 1 ((r : Int) + 1) +
        M 1 ((r : Int) - 1) + M 0 ((r : Int) + 1) - M 0 (r : Int)
) :=
(by
  classical
  intro a b r ha hb hr hbound N first shape G reindex H F m χ characteristic
    exponents weight M alternantCoeff shift signedWeights
  have hrs : r ≤ first := by
    dsimp only [first, N]
    omega
  have hsum : first + r + 2 = N := by
    dsimp only [first, N]
    omega
  -- Xiao, Theorem 1 fixes the ordered shape. In Lemma 3 the final specialization
  -- step is implemented directly in Fin 3: partitions with too many parts vanish,
  -- and strictly decreasing beta numbers isolate the chosen Schur coefficient.
  -- ThreeVariableSchurSpecialization concerns restriction from a larger alphabet.
  -- ThirdWeightPolynomials packages the same monomial weights as univariate
  -- coefficients. This endpoint extracts the weights before that packaging.
  have hshape := threeRowWeylPartition hr hrs
    (by simpa only [Multiset.sum_coe, List.sum_cons, List.sum_nil, add_zero, Nat.add_assoc] using hsum)
  have hextract : alternantCoeff =
      TauCeti.ClassFunction.characterPairing
        (TauCeti.ClassFunction.ofFDRep (TauCeti.spechtModuleℂ shape)) χ :=
    threeRowWeylExtract shape hshape.1 _ hshape.2 _
  -- The actual F is the induced module in FoulkesPermutationModule. That
  -- supplier implements Alphabeta Math's trivial-induction steps 1.1–4.1
  -- with the finite coinvariant model. Those steps require a finite G
  -- and trivial H-action, both present here. Character pairing applies
  -- directly to F. Swap the arguments to match Specht → F. The finite
  -- permutation group has positive cardinality, which is invertible in ℂ.
  let : Invertible (Nat.card G : Complex) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr (Nat.card_pos (α := G)).ne')
  have hmult : (m : Complex) = alternantCoeff := by
    rw [hextract]
    change (m : Complex) = TauCeti.ClassFunction.characterPairing
      (TauCeti.ClassFunction.ofFDRep (TauCeti.spechtModuleℂ shape))
      (TauCeti.ClassFunction.ofFDRep F)
    rw [TauCeti.ClassFunction.characterPairing_symm,
      TauCeti.ClassFunction.characterPairing_ofFDRep_eq_finrank]
  -- Xiao, Lemma 3, expands the Weyl alternant and groups the six terms.
  -- The inverse-permutation reindexing gives the article's shifts. The
  -- shape bounds ensure each shifted exponent is nonnegative here.
  have hshifted : alternantCoeff = signedWeights :=
    threeRowWeylShiftedCoeff characteristic (hr.trans hrs) hr
  -- Xiao, §5, records that the Dörfler–Ikenmeyer–Panova 18 March 2020 NSF
  -- preprint, Proposition 4.5 (PDF p. 10), uses [a]_q for a repeated
  -- third-weight-one monomial. Repeating exponent j gives q^(2*j), hence
  -- [a]_(q^2). At a = b = 4 and shape (11,3,2), the six counts give
  -- 14 - 10 - 9 + 5 + 4 - 3 = 1, while its Proposition 4.8 (PDF p. 12) gives 3.
  -- The prior-art report locates the same error in the 2019 arXiv preprint,
  -- Propositions 4.5 (p. 9) and 4.6 (p. 11). The two preprints are the scope
  -- of the comparison. This proof uses the characteristic coefficients.
  -- Xiao's Lemma 2 implements the correction when evaluating them.
  -- https://par.nsf.gov/servlets/purl/10173796
  -- https://arxiv.org/pdf/1901.04576
  -- The shape family is that of Theorem 1. The general Foulkes
  -- decomposition and worldwide novelty of this family remain unresolved.
  exact ⟨hmult, hshifted, hmult.trans (hshifted.trans
    (threeRowWeylSixWeights weight N first r hsum))⟩)

#print axioms SixTermWeylExpansion

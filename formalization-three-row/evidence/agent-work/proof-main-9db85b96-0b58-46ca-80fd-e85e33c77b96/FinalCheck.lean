import TauCeti.RepresentationTheory.Symmetric.FrobeniusCharacteristic
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Bialternant
import TauCeti.RepresentationTheory.Induction.Permutation
import TauCeti.RepresentationTheory.Induction.FiniteDimensional.Adjunction
import TauCeti.GroupTheory.Perm.WreathProduct.Basic
import FoulkesThreeRow.RepeatedThirdWeightCorrection
import FoulkesThreeRow.LowThirdWeightFormulas
import FoulkesThreeRow.SixTermWeylExpansion
import FoulkesThreeRow.UnorderedIntersectionTripleWeights

set_option maxHeartbeats 2000000

namespace FoulkesRepeatedWeightCounterexampleProof

open scoped BigOperators

private noncomputable def gaussianInt : Nat → Nat → Polynomial Int :=
  Nat.rec (motive := fun _ => Nat → Polynomial Int)
    (fun
      | 0 => 1
      | _ + 1 => 0)
    (fun _ previous => fun
      | 0 => 1
      | k + 1 => previous k + (Polynomial.X : Polynomial Int) ^ (k + 1) * previous (k + 1))

private def gaussianCoeff : Nat → Nat → Nat → Int
  | 0, 0, d => if d = 0 then 1 else 0
  | 0, _ + 1, _ => 0
  | _ + 1, 0, d => if d = 0 then 1 else 0
  | n + 1, k + 1, d =>
    gaussianCoeff n k d +
      if k + 1 ≤ d then gaussianCoeff n (k + 1) (d - (k + 1)) else 0

-- Take the coefficient of the q-Pascal recurrence before substituting any parameters.
private theorem coeff_gaussianInt (n k d : Nat) :
    (gaussianInt n k).coeff d = gaussianCoeff n k d := by
  induction n generalizing k d with
  | zero =>
    cases k with
    | zero => simp [gaussianInt, gaussianCoeff, Polynomial.coeff_one]
    | succ k => simp [gaussianInt, gaussianCoeff]
  | succ n ih =>
    cases k with
    | zero => simp [gaussianInt, gaussianCoeff, Polynomial.coeff_one]
    | succ k =>
      change (gaussianInt n k + (Polynomial.X : Polynomial Int) ^ (k + 1) *
        gaussianInt n (k + 1)).coeff d = _
      rw [Polynomial.coeff_add, Polynomial.coeff_X_pow_mul', ih, gaussianCoeff]
      by_cases h : k + 1 ≤ d <;> simp [h, ih]

private noncomputable def gaussianPolynomial (n k : Nat) : Polynomial Rat :=
  Polynomial.map (Int.castRingHom Rat) (gaussianInt n k)

private noncomputable def qIntegerPolynomial (n : Nat) : Polynomial Rat :=
  ∑ j ∈ Finset.range n, Polynomial.X ^ j

private theorem coeff_gaussian (n k d : Nat) :
    (gaussianPolynomial n k).coeff d = (gaussianCoeff n k d : Rat) := by
  rw [gaussianPolynomial, Polynomial.coeff_map, coeff_gaussianInt]
  rfl

private theorem coeff_product {R : Type*} [Semiring R] (p t : Polynomial R) (d : Nat) :
    (p * t).coeff d = ∑ j ∈ Finset.range (d + 1), p.coeff j * t.coeff (d - j) := by
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

private theorem coeff_weight [Semiring R] {n s : Nat} (hs : s ≤ n) (w : Nat → R) :
    (∑ j ∈ Finset.range (n + 1), Polynomial.monomial j (w j)).coeff s = w s := by
  classical
  rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single s]
  · exact Polynomial.coeff_monomial_same _ _
  · intro j _ h
    exact Polynomial.coeff_monomial_of_ne _ h.symm
  · intro h
    exact (h (Finset.mem_range.mpr (Nat.lt_succ_of_le hs))).elim

private theorem weight_table :
    ((qIntegerPolynomial 3 * gaussianPolynomial 7 3 + gaussianPolynomial 5 2 * gaussianPolynomial 6 2).coeff 3 = 14) ∧
    ((qIntegerPolynomial 4 * gaussianPolynomial 7 3).coeff 4 = 10) ∧
    ((qIntegerPolynomial 3 * gaussianPolynomial 7 3 + gaussianPolynomial 5 2 * gaussianPolynomial 6 2).coeff 2 = 9) ∧
    ((gaussianPolynomial 8 4).coeff 4 = 5) ∧
    ((qIntegerPolynomial 4 * gaussianPolynomial 7 3).coeff 2 = 4) ∧
    ((gaussianPolynomial 8 4).coeff 3 = 3) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [coeff_product, coeff_gaussian, gaussianCoeff, qIntegerPolynomial, Polynomial.finsetSum_coeff,
      Polynomial.coeff_X_pow, Polynomial.coeff_one, Polynomial.coeff_X, Finset.sum_range_succ]

private theorem printed_coefficient :
    let q : Polynomial Rat := Polynomial.X
    (gaussianPolynomial 6 4 * (q * (1 + q ^ 2) * (1 - q ^ 2 + q - q ^ 4)) +
      gaussianPolynomial 7 4 * (q ^ 5 - 1) + (1 - q) * gaussianPolynomial 8 4).coeff 4 = 3 := by
  dsimp only
  norm_num [coeff_product, coeff_gaussian, gaussianCoeff, Polynomial.coeff_X_pow,
    Polynomial.coeff_one, Polynomial.coeff_X, Finset.sum_range_succ]

private theorem corrected_coefficient :
    let q : Polynomial Rat := Polynomial.X
    ((q - q ^ 2) * (qIntegerPolynomial 3 * gaussianPolynomial 7 3 + gaussianPolynomial 5 2 * gaussianPolynomial 6 2) +
      (q ^ 2 - 1) * (qIntegerPolynomial 4 * gaussianPolynomial 7 3) + (1 - q) * gaussianPolynomial 8 4).coeff 4 = 1 := by
  dsimp only
  obtain ⟨h23, h14, h22, h04, h12, h03⟩ := weight_table
  set W₂ := qIntegerPolynomial 3 * gaussianPolynomial 7 3 + gaussianPolynomial 5 2 * gaussianPolynomial 6 2
  set W₁ := qIntegerPolynomial 4 * gaussianPolynomial 7 3
  set W₀ := gaussianPolynomial 8 4
  rw [sub_mul, sub_mul, sub_mul]
  have shift₁ (p : Polynomial Rat) : (Polynomial.X * p).coeff 4 = p.coeff 3 :=
    Polynomial.coeff_X_mul p 3
  have shift₂ (p : Polynomial Rat) : (Polynomial.X ^ 2 * p).coeff 4 = p.coeff 2 :=
    Polynomial.coeff_X_pow_mul p 2 2
  simp only [Polynomial.coeff_add, Polynomial.coeff_sub, shift₁, shift₂, one_mul,
    h23, h14, h22, h04, h12, h03]
  norm_num

-- Keep the size parameters symbolic when matching the representation-theoretic
-- suppliers. The size equalities specialize only the scalar coefficients.
private theorem counterexample_of_sizes : (
∀ (a b : Nat) (ha₄ : a = 4) (hb₄ : b = 4),
let r : Nat := 3
let N := a * b
let shape : Nat.Partition N :=
  Nat.Partition.ofSums N (↑([N - r - 2, r, 2] : List Nat) : Multiset Nat) (by
    have hN : N = 16 := by
      change a * b = 16
      rw [ha₄, hb₄]
    simp only [Multiset.sum_coe, List.sum_cons, List.sum_nil, add_zero]
    omega)
let G := Equiv.Perm (Fin N)
let reindex : Fin b × Fin a ≃ Fin N :=
  Equiv.trans finProdFinEquiv (finCongr (Nat.mul_comm b a))
let H : Subgroup G :=
  MonoidHom.range (MonoidHom.comp (MulEquiv.toMonoidHom (Equiv.permCongrHom reindex))
    (TauCeti.WreathProduct.imprimitiveToPerm (Equiv.Perm (Fin a)) (Fin b) (Fin a)))
let F : FDRep Complex G :=
  TauCeti.indFDRep (S := H) (FDRep.of (Representation.trivial Complex ↥H Complex))
let multiplicity : Nat := Module.finrank Complex (Quiver.Hom (TauCeti.spechtModuleℂ shape) F)
let χ := TauCeti.ClassFunction.ofFDRep F
let characteristic : MvPolynomial (Fin 3) Complex :=
  letI : DecidableEq (Fin 3) := Classical.decEq (Fin 3)
  Finset.sum Finset.univ (fun μ : Nat.Partition N =>
    TauCeti.ClassFunction.characterPairing
      (TauCeti.ClassFunction.ofFDRep (TauCeti.spechtModuleℂ μ)) χ •
      TauCeti.schurPoly (Fin 3) Complex μ)
let M (c s : Int) : Complex :=
  let i := (N : Int) - s - c
  if 0 ≤ i ∧ 0 ≤ s ∧ 0 ≤ c then
    AddMonoidAlgebra.coeff characteristic
      (Finsupp.single (0 : Fin 3) (Int.toNat i) +
        Finsupp.single (1 : Fin 3) (Int.toNat s) + Finsupp.single (2 : Fin 3) (Int.toNat c))
  else 0
let Triple := { t : Fin 3 → Fin (a + 1) //
  Finset.sum Finset.univ (fun i => Fin.val (t i)) = a }
let coordinateSum (i : Fin 3) (m : Sym Triple b) : Int :=
  Multiset.sum (Multiset.map (fun t : Triple => Int.ofNat (Fin.val (t.val i))) (Sym.toMultiset m))
let multisetCount (c s : Int) : Nat :=
  Fintype.card { m : Sym Triple b // coordinateSum 1 m = s ∧ coordinateSum 2 m = c }
let termIndices : List (Int × Int) := [(2, 3), (1, 4), (2, 2), (0, 4), (1, 2), (0, 3)]
let counts := List.map (fun p => multisetCount p.1 p.2) termIndices
let weylTerms := List.map (fun p => M p.1 p.2) termIndices
let q : Polynomial Rat := Polynomial.X
let qInteger (s : Nat) : Polynomial Rat :=
  Finset.sum (Finset.range s) (fun j => q ^ j)
let gaussianInt : Nat → Nat → Polynomial Int :=
  Nat.rec (motive := fun _ => Nat → Polynomial Int)
    (fun
      | 0 => 1
      | _ + 1 => 0)
    (fun _ previous => fun
      | 0 => 1
      | k + 1 => previous k + (Polynomial.X : Polynomial Int) ^ (k + 1) * previous (k + 1))
let gaussian (u v : Nat) : Polynomial Rat :=
  Polynomial.map (Int.castRingHom Rat) (gaussianInt u v)
let P (n : Nat) : Polynomial Rat := gaussian (a + n) n
let printedIndividual : Polynomial Rat :=
  gaussian (a + b - 2) a * (q * (1 + q ^ 2) * (1 - q ^ 2 + q - q ^ a)) +
    gaussian (a + b - 1) a * (q ^ (a + 1) - 1) + (1 - q) * gaussian (a + b) a
let correctedThirdWeightTwo : Polynomial Rat :=
  qInteger (a - 1) * P (b - 1) + gaussian (a + 1) 2 * P (b - 2)
let correctedIndividual : Polynomial Rat :=
  (q - q ^ 2) * correctedThirdWeightTwo +
    (q ^ 2 - 1) * (qInteger a * P (b - 1)) + (1 - q) * P b
weylTerms = List.map (fun n : Nat => (n : Complex)) counts ∧
  counts = [14, 10, 9, 5, 4, 3] ∧
  (multiplicity : Complex) = M 2 3 - M 1 4 - M 2 2 + M 0 4 + M 1 2 - M 0 3 ∧
  multiplicity = 1 ∧
  AddMonoidAlgebra.coeff printedIndividual (r + 1) = 3 ∧
  AddMonoidAlgebra.coeff correctedIndividual (r + 1) = (multiplicity : Rat)) :=
by
  intro a b ha₄ hb₄ r N shape G reindex H F multiplicity χ characteristic M Triple coordinateSum
    multisetCount termIndices counts weylTerms q qInteger gaussianInt gaussian P
    printedIndividual correctedThirdWeightTwo correctedIndividual
  -- Xiao, §2, orbit description: the unordered intersection-matrix supplier
  -- identifies these weights with the actual finite multiset cardinalities.
  -- It uses the registered Mackey steps 1.1 and 2.1–5.1, Frobenius reciprocity
  -- steps 1.1–2.1, and the parabolic intersection steps 1 and 2 (Prop. 7.3).
  have ha : 4 ≤ a := ha₄.ge
  have hb : 4 ≤ b := hb₄.ge
  have hN : N = 16 := by
    change a * b = 16
    rw [ha₄, hb₄]
  have orbit (c s : Int) : M c s = (multisetCount c s : Complex) :=
    UnorderedIntersectionTripleWeights a b ha hb c s
  have hWeylTerms : weylTerms = List.map (fun n : Nat => (n : Complex)) counts := by
    change termIndices.map (fun p => M p.1 p.2) =
      (termIndices.map (fun p => multisetCount p.1 p.2)).map (fun n : Nat => (n : Complex))
    rw [List.map_map]
    apply List.map_congr_left
    intro p _
    exact orbit p.1 p.2

  -- Compute §5's multiset counts via §2, Lemma 2 and the orbit equality.
  -- Coefficient extraction keeps the range condition s ≤ ab symbolic.
  -- Only the scalar q-Pascal coefficients are specialized.
  let weightPoly (c : Int) : Polynomial Complex :=
    Finset.sum (Finset.range (N + 1)) (fun s => Polynomial.monomial s (M c (s : Int)))
  have coeffWeight (c : Int) (s : Nat) (hs : s ≤ N) :
      (weightPoly c).coeff s = M c (s : Int) :=
    coeff_weight hs _
  have low :
      weightPoly 0 = Polynomial.map (Rat.castHom Complex) (P b) ∧
      weightPoly 1 = Polynomial.map (Rat.castHom Complex) (qInteger a * P (b - 1)) ∧
      weightPoly 2 = Polynomial.map (Rat.castHom Complex) correctedThirdWeightTwo :=
    LowThirdWeightFormulas a b ha hb
  have w₀poly : P b = gaussianPolynomial 8 4 := by
    change gaussianPolynomial (a + b) b = _
    rw [ha₄, hb₄]
  have w₁poly : qInteger a * P (b - 1) =
      qIntegerPolynomial 4 *
        gaussianPolynomial 7 3 := by
    change qIntegerPolynomial a *
      gaussianPolynomial (a + (b - 1)) (b - 1) = _
    rw [ha₄, hb₄]
  have w₂poly : correctedThirdWeightTwo =
      qIntegerPolynomial 3 * gaussianPolynomial 7 3 +
        gaussianPolynomial 5 2 * gaussianPolynomial 6 2 := by
    change qIntegerPolynomial (a - 1) *
        gaussianPolynomial (a + (b - 1)) (b - 1) +
      gaussianPolynomial (a + 1) 2 *
        gaussianPolynomial (a + (b - 2)) (b - 2) = _
    rw [ha₄, hb₄]
  have weight0 (s : Nat) (hs : s ≤ N) :
      M 0 (s : Int) = (((P b).coeff s : Rat) : Complex) := by
    rw [← coeffWeight 0 s hs, low.1, Polynomial.coeff_map]
    rfl
  have weight1 (s : Nat) (hs : s ≤ N) :
      M 1 (s : Int) = ((((qInteger a * P (b - 1)).coeff s) : Rat) : Complex) := by
    rw [← coeffWeight 1 s hs, low.2.1, Polynomial.coeff_map]
    rfl
  have weight2 (s : Nat) (hs : s ≤ N) :
      M 2 (s : Int) = (((correctedThirdWeightTwo.coeff s) : Rat) : Complex) := by
    rw [← coeffWeight 2 s hs, low.2.2, Polynomial.coeff_map]
    rfl
  obtain ⟨h23, h14, h22, h04, h12, h03⟩ :=
    weight_table
  have numericalWeights :
      M 2 3 = 14 ∧ M 1 4 = 10 ∧ M 2 2 = 9 ∧
      M 0 4 = 5 ∧ M 1 2 = 4 ∧ M 0 3 = 3 := by
    clear_value M
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · change M 2 ((3 : Nat) : Int) = 14
      rw [weight2 3 (by omega), w₂poly]
      exact_mod_cast h23
    · change M 1 ((4 : Nat) : Int) = 10
      rw [weight1 4 (by omega), w₁poly]
      exact_mod_cast h14
    · change M 2 ((2 : Nat) : Int) = 9
      rw [weight2 2 (by omega), w₂poly]
      exact_mod_cast h22
    · change M 0 ((4 : Nat) : Int) = 5
      rw [weight0 4 (by omega), w₀poly]
      exact_mod_cast h04
    · change M 1 ((2 : Nat) : Int) = 4
      rw [weight1 2 (by omega), w₁poly]
      exact_mod_cast h12
    · change M 0 ((3 : Nat) : Int) = 3
      rw [weight0 3 (by omega), w₀poly]
      exact_mod_cast h03
  obtain ⟨w23, w14, w22, w04, w12, w03⟩ := numericalWeights

  have fiber (c s : Int) (k : Nat) (h : M c s = (k : Complex)) :
      multisetCount c s = k := by
    have hc := (orbit c s).symm.trans h
    exact_mod_cast hc
  have hCounts : counts = [14, 10, 9, 5, 4, 3] := by
    change [multisetCount 2 3, multisetCount 1 4, multisetCount 2 2,
      multisetCount 0 4, multisetCount 1 2, multisetCount 0 3] = _
    rw [fiber 2 3 14 (by exact_mod_cast w23), fiber 1 4 10 (by exact_mod_cast w14),
      fiber 2 2 9 (by exact_mod_cast w22), fiber 0 4 5 (by exact_mod_cast w04),
      fiber 1 2 4 (by exact_mod_cast w12), fiber 0 3 3 (by exact_mod_cast w03)]

  -- Xiao, §2, Lemma 3: the range hypotheses are 2 ≤ 3 and 2*3+2 ≤ 4*4.
  -- The checked Weyl supplier uses trivial-induction steps 1.1–4.1 for
  -- the finite group with trivial H-action. The instantiated first row is 11.
  -- The terms in §5 exchange positions within each of the two signs.
  have hr : 2 ≤ r := by decide
  have hbound : 2 * r + 2 ≤ N := by omega
  have signed :
      (multiplicity : Complex) = M 2 3 - M 2 2 - M 1 4 + M 1 2 + M 0 4 - M 0 3 :=
    (SixTermWeylExpansion a b r ha hb hr hbound).2.2
  have signedInOrder :
      (multiplicity : Complex) = M 2 3 - M 1 4 - M 2 2 + M 0 4 + M 1 2 - M 0 3 := by
    clear_value M multiplicity
    rw [signed]
    ring
  have multOne : multiplicity = 1 := by
    clear_value M multiplicity
    rw [w23, w14, w22, w04, w12, w03] at signedInOrder
    norm_num at signedInOrder
    exact_mod_cast signedInOrder

  -- Xiao, §5 and the literature-error ledger. The 18 March 2020 NSF preprint
  -- of Dörfler–Ikenmeyer–Panova, Prop. 4.5 (PDF p. 10), replaces the diagonal
  -- contribution q^(2*j) by q^j. Prop. 4.8 (PDF p. 12) propagates the error.
  -- https://par.nsf.gov/servlets/purl/10173796
  -- RepeatedThirdWeightCorrection checks the propagated discrepancy in grouped
  -- weights. Here the reviewed endpoint uses the displayed Gaussian product
  -- from Prop. 4.8 with (1-q^4)/(1-q^2) simplified to 1+q^2, so we evaluate
  -- that precise form independently in degree 4. Lemma 2 gives the corrected 1.
  have printed : AddMonoidAlgebra.coeff printedIndividual (r + 1) = 3 := by
    let X : Polynomial Rat := Polynomial.X
    change (gaussianPolynomial (a + b - 2) a *
        (X * (1 + X ^ 2) * (1 - X ^ 2 + X - X ^ a)) +
      gaussianPolynomial (a + b - 1) a * (X ^ (a + 1) - 1) +
      (1 - X) * gaussianPolynomial (a + b) a).coeff 4 = 3
    rw [ha₄, hb₄]
    exact printed_coefficient
  have corrected :
      AddMonoidAlgebra.coeff correctedIndividual (r + 1) = (multiplicity : Rat) := by
    rw [multOne]
    change ((q - q ^ 2) * correctedThirdWeightTwo +
      (q ^ 2 - 1) * (qInteger a * P (b - 1)) + (1 - q) * P b).coeff 4 = 1
    rw [w₂poly, w₁poly, w₀poly]
    exact corrected_coefficient
  exact ⟨hWeylTerms, hCounts, signedInOrder, multOne, printed, corrected⟩

end FoulkesRepeatedWeightCounterexampleProof

theorem RepeatedWeightCounterexample : (let a : Nat := 4
let b : Nat := 4
let r : Nat := 3
let N := a * b
let shape : Nat.Partition N :=
  Nat.Partition.ofSums N (↑([11, 3, 2] : List Nat) : Multiset Nat) (by decide)
let G := Equiv.Perm (Fin N)
let reindex : Fin b × Fin a ≃ Fin N :=
  Equiv.trans finProdFinEquiv (finCongr (Nat.mul_comm b a))
let H : Subgroup G :=
  MonoidHom.range (MonoidHom.comp (MulEquiv.toMonoidHom (Equiv.permCongrHom reindex))
    (TauCeti.WreathProduct.imprimitiveToPerm (Equiv.Perm (Fin a)) (Fin b) (Fin a)))
let F : FDRep Complex G :=
  TauCeti.indFDRep (S := H) (FDRep.of (Representation.trivial Complex ↥H Complex))
let multiplicity : Nat := Module.finrank Complex (Quiver.Hom (TauCeti.spechtModuleℂ shape) F)
let χ := TauCeti.ClassFunction.ofFDRep F
let characteristic : MvPolynomial (Fin 3) Complex :=
  letI : DecidableEq (Fin 3) := Classical.decEq (Fin 3)
  Finset.sum Finset.univ (fun μ : Nat.Partition N =>
    TauCeti.ClassFunction.characterPairing
      (TauCeti.ClassFunction.ofFDRep (TauCeti.spechtModuleℂ μ)) χ •
      TauCeti.schurPoly (Fin 3) Complex μ)
let M (c s : Int) : Complex :=
  let i := (N : Int) - s - c
  if 0 ≤ i ∧ 0 ≤ s ∧ 0 ≤ c then
    AddMonoidAlgebra.coeff characteristic
      (Finsupp.single (0 : Fin 3) (Int.toNat i) +
        Finsupp.single (1 : Fin 3) (Int.toNat s) + Finsupp.single (2 : Fin 3) (Int.toNat c))
  else 0
let Triple := { t : Fin 3 → Fin (a + 1) //
  Finset.sum Finset.univ (fun i => Fin.val (t i)) = a }
let coordinateSum (i : Fin 3) (m : Sym Triple b) : Int :=
  Multiset.sum (Multiset.map (fun t : Triple => Int.ofNat (Fin.val (t.val i))) (Sym.toMultiset m))
let multisetCount (c s : Int) : Nat :=
  Fintype.card { m : Sym Triple b // coordinateSum 1 m = s ∧ coordinateSum 2 m = c }
let termIndices : List (Int × Int) := [(2, 3), (1, 4), (2, 2), (0, 4), (1, 2), (0, 3)]
let counts := List.map (fun p => multisetCount p.1 p.2) termIndices
let weylTerms := List.map (fun p => M p.1 p.2) termIndices
let q : Polynomial Rat := Polynomial.X
let qInteger (s : Nat) : Polynomial Rat :=
  Finset.sum (Finset.range s) (fun j => q ^ j)
let gaussianInt : Nat → Nat → Polynomial Int :=
  Nat.rec (motive := fun _ => Nat → Polynomial Int)
    (fun
      | 0 => 1
      | _ + 1 => 0)
    (fun _ previous => fun
      | 0 => 1
      | k + 1 => previous k + (Polynomial.X : Polynomial Int) ^ (k + 1) * previous (k + 1))
let gaussian (u v : Nat) : Polynomial Rat :=
  Polynomial.map (Int.castRingHom Rat) (gaussianInt u v)
let P (n : Nat) : Polynomial Rat := gaussian (a + n) n
let printedIndividual : Polynomial Rat :=
  gaussian (a + b - 2) a * (q * (1 + q ^ 2) * (1 - q ^ 2 + q - q ^ a)) +
    gaussian (a + b - 1) a * (q ^ (a + 1) - 1) + (1 - q) * gaussian (a + b) a
let correctedThirdWeightTwo : Polynomial Rat :=
  qInteger (a - 1) * P (b - 1) + gaussian (a + 1) 2 * P (b - 2)
let correctedIndividual : Polynomial Rat :=
  (q - q ^ 2) * correctedThirdWeightTwo +
    (q ^ 2 - 1) * (qInteger a * P (b - 1)) + (1 - q) * P b
weylTerms = List.map (fun n : Nat => (n : Complex)) counts ∧
  counts = [14, 10, 9, 5, 4, 3] ∧
  (multiplicity : Complex) = M 2 3 - M 1 4 - M 2 2 + M 0 4 + M 1 2 - M 0 3 ∧
  multiplicity = 1 ∧
  AddMonoidAlgebra.coeff printedIndividual (r + 1) = 3 ∧
  AddMonoidAlgebra.coeff correctedIndividual (r + 1) = (multiplicity : Rat)) :=
(FoulkesRepeatedWeightCounterexampleProof.counterexample_of_sizes 4 4 rfl rfl)

#print axioms RepeatedWeightCounterexample

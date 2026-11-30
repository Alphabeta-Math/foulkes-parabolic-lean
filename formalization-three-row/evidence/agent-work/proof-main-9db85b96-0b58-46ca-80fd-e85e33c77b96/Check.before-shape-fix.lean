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

private noncomputable def gaussian (n k : Nat) : Polynomial Rat :=
  Polynomial.map (Int.castRingHom Rat) (gaussianInt n k)

private noncomputable def qInteger (n : Nat) : Polynomial Rat :=
  ∑ j ∈ Finset.range n, Polynomial.X ^ j

private theorem coeff_gaussian (n k d : Nat) :
    (gaussian n k).coeff d = (gaussianCoeff n k d : Rat) := by
  rw [gaussian, Polynomial.coeff_map, coeff_gaussianInt]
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
    ((qInteger 3 * gaussian 7 3 + gaussian 5 2 * gaussian 6 2).coeff 3 = 14) ∧
    ((qInteger 4 * gaussian 7 3).coeff 4 = 10) ∧
    ((qInteger 3 * gaussian 7 3 + gaussian 5 2 * gaussian 6 2).coeff 2 = 9) ∧
    ((gaussian 8 4).coeff 4 = 5) ∧
    ((qInteger 4 * gaussian 7 3).coeff 2 = 4) ∧
    ((gaussian 8 4).coeff 3 = 3) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [coeff_product, coeff_gaussian, gaussianCoeff, qInteger, Polynomial.finsetSum_coeff,
      Polynomial.coeff_X_pow, Polynomial.coeff_one, Polynomial.coeff_X, Finset.sum_range_succ]

private theorem printed_coefficient :
    let q : Polynomial Rat := Polynomial.X
    (gaussian 6 4 * (q * (1 + q ^ 2) * (1 - q ^ 2 + q - q ^ 4)) +
      gaussian 7 4 * (q ^ 5 - 1) + (1 - q) * gaussian 8 4).coeff 4 = 3 := by
  dsimp only
  norm_num [coeff_product, coeff_gaussian, gaussianCoeff, Polynomial.coeff_X_pow,
    Polynomial.coeff_one, Polynomial.coeff_X, Finset.sum_range_succ]

private theorem corrected_coefficient :
    let q : Polynomial Rat := Polynomial.X
    ((q - q ^ 2) * (qInteger 3 * gaussian 7 3 + gaussian 5 2 * gaussian 6 2) +
      (q ^ 2 - 1) * (qInteger 4 * gaussian 7 3) + (1 - q) * gaussian 8 4).coeff 4 = 1 := by
  dsimp only
  obtain ⟨h23, h14, h22, h04, h12, h03⟩ := weight_table
  set W₂ := qInteger 3 * gaussian 7 3 + gaussian 5 2 * gaussian 6 2
  set W₁ := qInteger 4 * gaussian 7 3
  set W₀ := gaussian 8 4
  rw [sub_mul, sub_mul, sub_mul]
  have shift₁ (p : Polynomial Rat) : (Polynomial.X * p).coeff 4 = p.coeff 3 :=
    Polynomial.coeff_X_mul p 3
  have shift₂ (p : Polynomial Rat) : (Polynomial.X ^ 2 * p).coeff 4 = p.coeff 2 :=
    Polynomial.coeff_X_pow_mul p 2 2
  simp only [Polynomial.coeff_add, Polynomial.coeff_sub, shift₁, shift₂, one_mul,
    h23, h14, h22, h04, h12, h03]
  norm_num

end FoulkesRepeatedWeightCounterexampleProof

set_option diagnostics true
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
(by
  trace "start"
  intro a b r N shape G reindex H F multiplicity χ characteristic M Triple coordinateSum
    multisetCount termIndices counts weylTerms q qInteger gaussianInt gaussian P
    printedIndividual correctedThirdWeightTwo correctedIndividual
  trace "intro"
  -- Xiao, §2, orbit description: the unordered intersection-matrix supplier
  -- identifies these weights with the actual finite multiset cardinalities.
  have ha : 4 ≤ a := by decide
  have hb : 4 ≤ b := by decide
  trace "hypotheses"
  have orbit (c s : Int) : M c s = (multisetCount c s : Complex) := by
    clear multiplicity shape
    clear_value a b
    exact UnorderedIntersectionTripleWeights a b ha hb c s
  trace "orbit"
  have hWeylTerms : weylTerms = List.map (fun n : Nat => (n : Complex)) counts := by
    change termIndices.map (fun p => M p.1 p.2) =
      (termIndices.map (fun p => multisetCount p.1 p.2)).map (fun n : Nat => (n : Complex))
    rw [List.map_map]
    apply List.map_congr_left
    intro p _
    exact orbit p.1 p.2

  trace "hWeylTerms"
  -- Xiao, §2, Lemma 2: coefficient extraction uses the symbolic range
  -- condition s ≤ ab. Only the scalar q-Pascal coefficients are specialized.
  let weightPoly (c : Int) : Polynomial Complex :=
    Finset.sum (Finset.range (N + 1)) (fun s => Polynomial.monomial s (M c (s : Int)))
  have coeffWeight (c : Int) (s : Nat) (hs : s ≤ N) :
      (weightPoly c).coeff s = M c (s : Int) :=
    FoulkesRepeatedWeightCounterexampleProof.coeff_weight hs _
  trace "weightPoly"
  have low :
      weightPoly 0 = Polynomial.map (Rat.castHom Complex) (P b) ∧
      weightPoly 1 = Polynomial.map (Rat.castHom Complex) (qInteger a * P (b - 1)) ∧
      weightPoly 2 = Polynomial.map (Rat.castHom Complex) correctedThirdWeightTwo := by
    clear multiplicity shape
    clear_value a b
    exact LowThirdWeightFormulas a b ha hb
  trace "low"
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
  trace "coeffWeightMap"
  obtain ⟨h23, h14, h22, h04, h12, h03⟩ :=
    FoulkesRepeatedWeightCounterexampleProof.weight_table
  have w23 : M 2 3 = 14 := by rw [weight2 3 (by decide)]; exact_mod_cast h23
  have w14 : M 1 4 = 10 := by rw [weight1 4 (by decide)]; exact_mod_cast h14
  have w22 : M 2 2 = 9 := by rw [weight2 2 (by decide)]; exact_mod_cast h22
  have w04 : M 0 4 = 5 := by rw [weight0 4 (by decide)]; exact_mod_cast h04
  have w12 : M 1 2 = 4 := by rw [weight1 2 (by decide)]; exact_mod_cast h12
  have w03 : M 0 3 = 3 := by rw [weight0 3 (by decide)]; exact_mod_cast h03

  trace "weights"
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

  trace "count"
  -- Xiao, §2, Lemma 3: the range hypotheses are 2 ≤ 3 and 2*3+2 ≤ 4*4.
  -- The instantiated first row is 11. In §5 the two negative and the
  -- two positive terms exchange positions within their respective signs.
  have hr : 2 ≤ r := by decide
  have hbound : 2 * r + 2 ≤ N := by decide
  have signed :
      (multiplicity : Complex) = M 2 3 - M 2 2 - M 1 4 + M 1 2 + M 0 4 - M 0 3 := by
    have parts : shape.parts = (↑([N - r - 2, r, 2] : List Nat) : Multiset Nat) := rfl
    clear_value shape a b
    let supplierShape : Nat.Partition N :=
      Nat.Partition.ofSums N (↑([N - r - 2, r, 2] : List Nat) : Multiset Nat) (by
        simp only [Multiset.sum_coe, List.sum_cons, List.sum_nil, add_zero]
        omega)
    have sameShape : shape = supplierShape := Nat.Partition.ext parts
    have sameMultiplicity :
        multiplicity = Module.finrank Complex (Quiver.Hom (TauCeti.spechtModuleℂ supplierShape) F) := by
      change Module.finrank Complex (Quiver.Hom (TauCeti.spechtModuleℂ shape) F) = _
      rw [sameShape]
    rw [sameMultiplicity]
    exact (SixTermWeylExpansion a b r ha hb hr hbound).2.2
  trace "signed"
  have signedInOrder :
      (multiplicity : Complex) = M 2 3 - M 1 4 - M 2 2 + M 0 4 + M 1 2 - M 0 3 := by
    clear_value M multiplicity
    rw [signed]
    ring
  trace "signedInOrder"
  have multOne : multiplicity = 1 := by
    clear_value M multiplicity
    rw [w23, w14, w22, w04, w12, w03] at signedInOrder
    norm_num at signedInOrder
    exact_mod_cast signedInOrder

  trace "multOne"
  -- Xiao, §5 and the literature-error ledger. The 18 March 2020 NSF preprint
  -- of Dörfler–Ikenmeyer–Panova, Prop. 4.5 (PDF p. 10), replaces the diagonal
  -- contribution q^(2*j) by q^j. Prop. 4.8 (PDF p. 12) propagates the error.
  -- https://par.nsf.gov/servlets/purl/10173796
  -- RepeatedThirdWeightCorrection checks the propagated discrepancy in grouped
  -- weights. Here the reviewed endpoint uses the displayed Gaussian product
  -- from Prop. 4.8 with (1-q^4)/(1-q^2) simplified to 1+q^2, so we evaluate
  -- that precise form independently in degree 4. Lemma 2 gives the corrected 1.
  have corrected :
      AddMonoidAlgebra.coeff correctedIndividual (r + 1) = (multiplicity : Rat) := by
    rw [multOne]
    exact FoulkesRepeatedWeightCounterexampleProof.corrected_coefficient
  trace "end"
  exact ⟨hWeylTerms, hCounts, signedInOrder, multOne,
    FoulkesRepeatedWeightCounterexampleProof.printed_coefficient, corrected⟩)

#print axioms RepeatedWeightCounterexample

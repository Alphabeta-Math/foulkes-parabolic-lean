import TauCeti.RepresentationTheory.Symmetric.FrobeniusCharacteristic
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Bialternant
import TauCeti.RepresentationTheory.Induction.Permutation
import TauCeti.RepresentationTheory.Induction.FiniteDimensional.Adjunction
import TauCeti.GroupTheory.Perm.WreathProduct.Basic
import FoulkesThreeRow.GaussianProductMultiplicity
import FoulkesThreeRow.KohTreeExpansion
import FoulkesThreeRow.MarkedKohTreePairs
import FoulkesThreeRow.QIntegerProductMarkingIdentity
set_option maxHeartbeats 2000000

namespace PositiveCountingProof

noncomputable section

open Polynomial
open scoped BigOperators

private abbrev Label := Nat × Nat × (Σ d : Nat, Nat.Partition d)
private abbrev Branch (label : Label) := Fin label.1
private abbrev Tree := WType Branch

private abbrev orderedLabels : Tree → List Nat :=
  WType.elim (List Nat) (fun node =>
    if node.1.1 = 0 then [node.1.2.1] else List.flatten (List.ofFn node.2))

private abbrev unorderedLabels : Tree → Multiset Nat :=
  WType.elim (Multiset Nat) (fun node =>
    if node.1.1 = 0 then {node.1.2.1}
    else ∑ i : Branch node.1, node.2 i)

private theorem flatten_multiset {n : Nat} (children : Fin n → List Nat) :
    (↑(List.ofFn children).flatten : Multiset Nat) =
      ∑ i : Fin n, (↑(children i) : Multiset Nat) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.flatten_cons, ← Multiset.coe_add, Fin.sum_univ_succ, ih]

private theorem orderedLabels_multiset (tree : Tree) :
    (↑(orderedLabels tree) : Multiset Nat) = unorderedLabels tree := by
  induction tree with
  | mk label children ih =>
    simp only [orderedLabels, unorderedLabels, WType.elim]
    split
    · rfl
    · rw [flatten_multiset]
      exact Finset.sum_congr rfl (fun i _ => ih i)

private abbrev qInteger (s : Nat) : Polynomial Rat :=
  ∑ i ∈ Finset.range s, (X : Polynomial Rat) ^ i

private abbrev labelProduct (labels : List Nat) : Polynomial Rat :=
  (labels.map (fun d => qInteger (d + 1))).prod

private abbrev treeShift (n k : Nat) (tree : Tree) : Nat :=
  (n * k - (orderedLabels tree).sum) / 2

private abbrev treeWeight (n k : Nat) (tree : Tree) : Polynomial Rat :=
  X ^ treeShift n k tree * labelProduct (orderedLabels tree)

private theorem weight_ordered (n k : Nat) (tree : Tree) :
    (X : Polynomial Rat) ^ ((n * k - (unorderedLabels tree).sum) / 2) *
        ((unorderedLabels tree).map (fun d => qInteger (d + 1))).prod =
      treeWeight n k tree := by
  rw [← orderedLabels_multiset, Multiset.sum_coe, Multiset.map_coe, Multiset.prod_coe]

private theorem treeShift_spec {n k : Nat} {tree : Tree}
    (h : ∃ shift : Nat, 2 * shift + (unorderedLabels tree).sum = n * k) :
    2 * treeShift n k tree + (orderedLabels tree).sum = n * k := by
  obtain ⟨shift, hshift⟩ := h
  rw [← orderedLabels_multiset, Multiset.sum_coe] at hshift
  change 2 * ((n * k - (orderedLabels tree).sum) / 2) + (orderedLabels tree).sum = n * k
  omega

private theorem pairShift_eq {a b u v s : Nat} {left right : List Nat}
    (ha : 4 ≤ a) (hb : 4 ≤ b)
    (hu : 2 * u + left.sum = (b - 3) * 2)
    (hv : 2 * v + right.sum = (a - 2) * b)
    (hs : 2 * (s : Int) + ((left ++ right).sum : Int) = ((a * b : Nat) : Int) - 6) :
    u + v = s := by
  have hu' : 2 * (u : Int) + (left.sum : Int) = ((b - 3 : Nat) : Int) * 2 := by
    exact_mod_cast hu
  have hv' : 2 * (v : Int) + (right.sum : Int) = ((a - 2 : Nat) : Int) * (b : Int) := by
    exact_mod_cast hv
  have hleft : ((b - 3 : Nat) : Int) = (b : Int) - 3 := by omega
  have hright : ((a - 2 : Nat) : Int) = (a : Int) - 2 := by omega
  rw [hleft] at hu'
  rw [hright] at hv'
  rw [List.sum_append, Int.natCast_add, Int.natCast_mul] at hs
  have h : (u : Int) + (v : Int) = (s : Int) := by linarith
  exact_mod_cast h

private theorem shifted_coeff {r : Nat} (hr : 2 ≤ r)
    (shift : Nat) (p : Polynomial Rat) :
    ((1 - X) * (X ^ shift * p)).coeff (r - 2) =
      if (r : Int) - 2 - (shift : Int) < 0 then 0
      else ((1 - X) * p).coeff ((r : Int) - 2 - (shift : Int)).toNat := by
  rw [← mul_assoc, mul_comm (1 - X), mul_assoc, Polynomial.coeff_X_pow_mul']
  have hneg : (r : Int) - 2 - (shift : Int) < 0 ↔ ¬ shift ≤ r - 2 := by omega
  have hdegree : ((r : Int) - 2 - (shift : Int)).toNat = r - 2 - shift := by omega
  by_cases h : shift ≤ r - 2 <;> simp [h, hneg, hdegree]

private theorem pair_weight (a b : Nat) (left right : Tree) :
    treeWeight (b - 3) 2 left * treeWeight (a - 2) b right =
      X ^ (treeShift (b - 3) 2 left + treeShift (a - 2) b right) *
        labelProduct (orderedLabels left ++ orderedLabels right) := by
  simp only [treeWeight, labelProduct, pow_add, List.map_append, List.prod_append]
  ac_rfl

private theorem product_sum_coeff {α β : Type*} (s : Finset α) (t : Finset β)
    (f : α → Polynomial Rat) (g : β → Polynomial Rat) (n : Nat) :
    ((1 - X) * (∑ x ∈ s, f x) * (∑ y ∈ t, g y)).coeff n =
      ∑ p ∈ s ×ˢ t, ((1 - X) * (f p.1 * g p.2)).coeff n := by
  simp only [Finset.sum_product, mul_assoc, Finset.sum_mul, Finset.mul_sum]
  simp only [← Polynomial.lcoeff_apply n, map_sum]
  exact Finset.sum_comm

private theorem card_markings {α β γ : Type*} [DecidableEq (α × β)]
    (pairs : Finset (α × β × γ)) (base : α × β) (markings : Finset γ)
    (hmem : ∀ marks, (base.1, base.2, marks) ∈ pairs ↔ marks ∈ markings) :
    markings.card = (pairs.filter (fun p => (p.1, p.2.1) = base)).card := by
  refine Finset.card_bij' (fun m _ => (base.1, base.2, m)) (fun p _ => p.2.2)
    (fun m hm => Finset.mem_filter.mpr ⟨(hmem m).mpr hm, rfl⟩) ?_ (fun _ _ => rfl) ?_
  · rintro ⟨x, y, m⟩ hm
    obtain ⟨hp, he⟩ := Finset.mem_filter.mp hm
    change (x, y) = base at he
    exact (hmem m).mp (by simpa only [← he] using hp)
  · rintro ⟨x, y, m⟩ hm
    have he : (x, y) = base := (Finset.mem_filter.mp hm).2
    rw [← he]

private theorem complex_coeff (p q : Polynomial Rat) (n : Nat) :
    ((1 - X) * p.map (Rat.castHom Complex) * q.map (Rat.castHom Complex)).coeff n =
      ((((1 - X) * p * q).coeff n : Rat) : Complex) := by
  have hmap : (((1 - X) * p * q) : Polynomial Rat).map (Rat.castHom Complex) =
      (1 - X) * p.map (Rat.castHom Complex) * q.map (Rat.castHom Complex) := by
    rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_one, Polynomial.map_X]
  rw [← hmap, Polynomial.coeff_map]
  rfl

end

end PositiveCountingProof

theorem PositiveCountingRule : (
let Label := Nat × Nat × (Σ d : Nat, Nat.Partition d)
let Branch := fun label : Label => Fin label.1
let Tree := WType Branch
let nodeRule := fun (label : Label) (childTypes : Branch label → Nat → Nat → Prop)
    (n k : Nat) =>
  let arity := label.1
  let c := label.2.1
  let d := label.2.2.1
  let parts := Nat.Partition.parts label.2.2.2
  c = n ∧ d = k ∧
    (if arity = 0 then
      d = 1 ∧ parts = {1}
    else
      2 ≤ d ∧
      let sizes := Multiset.toFinset parts
      ∃ h : Finset.card sizes = arity, ∀ i : Branch label,
        let j := Finset.orderEmbOfFin sizes h i
        let columnSum := Finset.sum (Finset.range j) (fun h =>
          Multiset.card (Multiset.filter (fun p => h < p) parts))
        let childC := (Int.ofNat c + 2) * Int.ofNat j - 2 * Int.ofNat columnSum
        0 ≤ childC ∧ childTypes i (Int.toNat childC) (Multiset.count j parts))
let isKohTree : Tree → Nat → Nat → Prop :=
  WType.elim (Nat → Nat → Prop) (fun node => nodeRule node.1 node.2)
let leafLabels : Tree → List Nat :=
  WType.elim (List Nat) (fun node =>
    if node.1.1 = 0 then [node.1.2.1]
    else List.flatten (List.ofFn node.2))
let admissible := fun (labels : List Nat) (marks : List Int) (D t : Int) =>
  List.length marks = List.length labels ∧
    List.head? marks = Option.some 0 ∧
    (∃ shift : Nat, 2 * Int.ofNat shift + Int.ofNat (List.sum labels) = D ∧
      List.getLast? marks = Option.some (t - Int.ofNat shift)) ∧
    (∀ i : Nat, i + 1 < List.length labels →
      let k := List.getD marks i 0
      let next := List.getD marks (i + 1) 0
      k ≤ next ∧
        next - k ≤ Min.min (Int.ofNat (List.sum (List.take (i + 1) labels)) - 2 * k)
          (Int.ofNat (List.getD labels (i + 1) 0)))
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
    Equiv.trans _root_.finProdFinEquiv (_root_.finCongr (Nat.mul_comm b a))
  let H : Subgroup G :=
    MonoidHom.range (MonoidHom.comp (MulEquiv.toMonoidHom (Equiv.permCongrHom reindex))
      (TauCeti.WreathProduct.imprimitiveToPerm (Equiv.Perm (Fin a)) (Fin b) (Fin a)))
  let F : FDRep Complex G :=
    TauCeti.indFDRep (S := H) (FDRep.of (Representation.trivial Complex ↥H Complex))
  let m : Nat := Module.finrank Complex (Quiver.Hom (TauCeti.spechtModuleℂ shape) F)
  let D := Int.ofNat (a * b) - 6
  let t := Int.ofNat r - 2
  ∃ markedPairs : Finset (Tree × Tree × List Int),
    (∀ (first second : Tree) (marks : List Int),
      (first, second, marks) ∈ markedPairs ↔
        isKohTree first (b - 3) 2 ∧ isKohTree second (a - 2) b ∧
          admissible (leafLabels first ++ leafLabels second) marks D t) ∧
    m = Finset.card markedPairs
) :=
(by
  classical
  open PositiveCountingProof in
  intro _ _ _ _ _ _ _ a b r ha hb hr hbound _ _ _ _ _ _ _ m _ _
  -- Theorem 5 (p. 4), step 1 of its proof in reading order. Apply the §3
  -- KOH expansion (Pak–Panova–Swanson, arXiv:2511.02312v3, Prop. 3.4).
  -- The ordered fold is needed for the marks. The expansion uses the same leaves
  -- as a multiset, and its sum and commutative product agree with the list folds.
  obtain ⟨leftTrees, hleft, hleftShift, hleftGauss⟩ := KohTreeExpansion (b - 3) 2 (by omega)
  obtain ⟨rightTrees, hright, hrightShift, hrightGauss⟩ := KohTreeExpansion (a - 2) b (by omega)
  change KohExpansionProof.gaussian (b - 3 + 2) 2 =
    ∑ T ∈ leftTrees, (Polynomial.X : Polynomial Rat) ^ (((b - 3) * 2 -
      (unorderedLabels T).sum) / 2) * ((unorderedLabels T).map (fun d => qInteger (d + 1))).prod
    at hleftGauss
  change KohExpansionProof.gaussian (a - 2 + b) b =
    ∑ T ∈ rightTrees, (Polynomial.X : Polynomial Rat) ^ (((a - 2) * b -
      (unorderedLabels T).sum) / 2) * ((unorderedLabels T).map (fun d => qInteger (d + 1))).prod
    at hrightGauss
  have hlIndex : b - 3 + 2 = b - 1 := by omega
  have hrIndex : a - 2 + b = a + b - 2 := by omega
  rw [hlIndex] at hleftGauss
  rw [hrIndex] at hrightGauss
  simp only [weight_ordered] at hleftGauss hrightGauss
  obtain ⟨pairs, hpairs⟩ := MarkedKohTreePairs a b r ha hb hr hbound
  refine ⟨pairs, hpairs, ?_⟩
  let treePair (p : Tree × Tree × List Int) : Tree × Tree := (p.1, p.2.1)
  let bases := leftTrees ×ˢ rightTrees
  have hmaps : (pairs : Set (Tree × Tree × List Int)).MapsTo treePair bases := by
    rintro ⟨L, R, marks⟩ h
    have hv := (hpairs L R marks).mp h
    exact Finset.mem_product.mpr ⟨(hleft L).mpr hv.1, (hright R).mpr hv.2.1⟩
  -- Theorem 5, step 2: the two shifts add to the unique shift for D = ab - 6.
  -- Step 3 applies the marking identity (Pak–Panova–Swanson, Lemma 4.2).
  -- Its first-half bound comes from 2*r+2 ≤ a*b. The coefficient guard
  -- implements the negative degree case.
  have hcount (p : Tree × Tree) (hp : p ∈ bases) :
      ((1 - Polynomial.X) * (treeWeight (b - 3) 2 p.1 * treeWeight (a - 2) b p.2)).coeff (r - 2) =
        ((pairs.filter (fun x => treePair x = p)).card : Rat) := by
    obtain ⟨hL, hR⟩ := Finset.mem_product.mp hp
    have hvL := (hleft p.1).mp hL
    have hvR := (hright p.2).mp hR
    obtain ⟨shift, hshift, markings, hmarks, hmarkCoeff⟩ :=
      QIntegerProductMarkingIdentity a b r ha hb hr hbound p.1 p.2 hvL hvR
    have hs := pairShift_eq ha hb
      (treeShift_spec (hleftShift p.1 hL)) (treeShift_spec (hrightShift p.2 hR)) hshift
    have hc := card_markings pairs p markings (fun marks =>
      (hpairs p.1 p.2 marks).trans ⟨fun h => (hmarks marks).mpr h.2.2,
        fun h => ⟨hvL, hvR, (hmarks marks).mp h⟩⟩)
    rw [pair_weight, hs, shifted_coeff hr]
    change (if (r : Int) - 2 - (shift : Int) < 0 then 0
      else ((1 - Polynomial.X) * labelProduct (orderedLabels p.1 ++ orderedLabels p.2)).coeff
        ((r : Int) - 2 - (shift : Int)).toNat) = (markings.card : Rat) at hmarkCoeff
    exact hmarkCoeff.trans (congrArg (fun n : Nat => (n : Rat)) hc)
  -- Theorem 5, step 4: sum over the fibres of the projection of the registered
  -- marked finset. Keeping that finset makes the final cardinality exact.
  have hcoeff :
      ((1 - Polynomial.X) * KohExpansionProof.gaussian (b - 1) 2 *
        KohExpansionProof.gaussian (a + b - 2) b).coeff (r - 2) = (pairs.card : Rat) := by
    rw [hleftGauss, hrightGauss, product_sum_coeff]
    change (∑ p ∈ bases, ((1 - Polynomial.X) *
      (treeWeight (b - 3) 2 p.1 * treeWeight (a - 2) b p.2)).coeff (r - 2)) = (pairs.card : Rat)
    rw [Finset.sum_congr rfl hcount, ← Nat.cast_sum, ← Finset.card_eq_sum_card_fiberwise hmaps]
  -- Step 5: Theorem 1 identifies the coefficient with the genuine Specht Hom
  -- dimension. Use its corrected weight computation. DIP's inspected NSF
  -- preprint of 18 March 2020 (https://par.nsf.gov/servlets/purl/10173796)
  -- uses [a]_q in Prop. 4.5 (p. 10) for repeated weights of degree 2*j.
  -- These contribute [a]_(q^2). Prop. 4.8 (p. 12) propagates the error.
  -- At (a,b) = (4,4) with shape (11,3,2), the six Weyl terms give
  -- 14-10-9+5+4-3 = 1, while the printed individual formula gives 3.
  -- GaussianProductMultiplicity uses the article's corrected Lemma 2.
  have hm := GaussianProductMultiplicity a b r ha hb hr hbound
  change (m : Complex) =
    ((1 - Polynomial.X) *
      (KohExpansionProof.gaussian (b - 1) 2).map (Rat.castHom Complex) *
      (KohExpansionProof.gaussian (a + b - 2) b).map (Rat.castHom Complex)).coeff (r - 2) at hm
  rw [complex_coeff, hcoeff, Rat.cast_natCast] at hm
  exact Nat.cast_injective hm)

#print axioms PositiveCountingRule
#print axioms GaussianProductMultiplicity
#print axioms KohTreeExpansion
#print axioms MarkedKohTreePairs
#print axioms QIntegerProductMarkingIdentity

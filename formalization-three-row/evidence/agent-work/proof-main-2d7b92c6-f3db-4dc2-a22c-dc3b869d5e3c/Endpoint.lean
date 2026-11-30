import TauCeti.RepresentationTheory.Symmetric.FrobeniusCharacteristic
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Bialternant
import TauCeti.RepresentationTheory.Induction.Permutation
import TauCeti.RepresentationTheory.Induction.FiniteDimensional.Adjunction
import TauCeti.GroupTheory.Perm.WreathProduct.Basic
import FoulkesThreeRow.KohTreeType
import FoulkesThreeRow.GaussianRectangleEnumeration

set_option maxHeartbeats 2000000

namespace KohExpansionProof
noncomputable section
open Finset Polynomial
open scoped BigOperators

private abbrev Label := Nat × Nat × (Σ d : Nat, Nat.Partition d)
private abbrev Branch (label : Label) := Fin label.1
private abbrev Tree := WType Branch
abbrev sizes (s : Multiset Nat) := s.toFinset
abbrev column (s : Multiset Nat) (h : Nat) :=
  (s.filter (fun p => h < p)).card
abbrev columnSum (s : Multiset Nat) (j : Nat) :=
  ∑ h ∈ range j, column s h
abbrev childWidth (s : Multiset Nat) (n j : Nat) : Int :=
  (Int.ofNat n + 2) * Int.ofNat j - 2 * Int.ofNat (columnSum s j)
private abbrev nodeRule (label : Label) (childTypes : Branch label → Nat → Nat → Prop)
    (n k : Nat) :=
  let arity := label.1
  let c := label.2.1
  let d := label.2.2.1
  let parts := label.2.2.2.parts
  c = n ∧ d = k ∧
    (if arity = 0 then
      d = 1 ∧ parts = {1}
    else
      2 ≤ d ∧ ∃ h : (sizes parts).card = arity, ∀ i : Branch label,
        let j := (sizes parts).orderEmbOfFin h i
        let childC := childWidth parts c j
        0 ≤ childC ∧ childTypes i childC.toNat (parts.count j))

private abbrev valid : Tree → Nat → Nat → Prop :=
  WType.elim (Nat → Nat → Prop) (fun node => nodeRule node.1 node.2)

private abbrev leafLabels : Tree → Multiset Nat :=
  WType.elim (Multiset Nat) (fun node =>
    if node.1.1 = 0 then {node.1.2.1}
    else ∑ i : Branch node.1, node.2 i)

private abbrev qInteger (s : Nat) : Polynomial Rat :=
  ∑ i ∈ range s, (X : Polynomial Rat) ^ i

abbrev gaussianInt : Nat → Nat → Polynomial Int :=
  Nat.rec (motive := fun _ => Nat → Polynomial Int)
    (fun
      | 0 => 1
      | _ + 1 => 0)
    (fun _ previous => fun
      | 0 => 1
      | k + 1 => previous k + (X : Polynomial Int) ^ (k + 1) * previous (k + 1))

abbrev gaussian (u v : Nat) : Polynomial Rat :=
  Polynomial.map (Int.castRingHom Rat) (gaussianInt u v)

private theorem sumByCount (s : Multiset Nat) (f : Nat → Nat) :
    (s.map f).sum = ∑ j ∈ sizes s, s.count j * f j := by
  simpa [nsmul_eq_mul] using (Finset.sum_multiset_map_count s f)

private theorem sumParts {k : Nat} (μ : Nat.Partition k) :
    ∑ j ∈ sizes μ.parts, μ.parts.count j * j = k := by
  simpa [μ.parts_sum] using (sumByCount μ.parts id).symm

private theorem memSizes {k : Nat} (μ : Nat.Partition k) {j : Nat}
    (hj : j ∈ sizes μ.parts) : 0 < j ∧ j ≤ k := by
  have hm := Multiset.mem_toFinset.mp hj
  exact ⟨μ.parts_pos hm, μ.parts_sum ▸ Multiset.le_sum_of_mem hm⟩

private theorem columnByCount (s : Multiset Nat) (h : Nat) :
    column s h = ∑ j ∈ sizes s, if h < j then s.count j else 0 := by
  have hcard (t : Multiset Nat) :
      (t.map (fun j => if h < j then 1 else 0)).sum = column t h := by
    induction t using Multiset.induction_on with
    | empty => simp [column]
    | cons x t ih =>
      by_cases hx : h < x <;> simp [column, hx, ih, Nat.add_comm]
  rw [← hcard, sumByCount]
  apply sum_congr rfl
  intro j hj
  split <;> simp_all

private theorem sumColumns {k : Nat} (μ : Nat.Partition k) :
    ∑ h ∈ range k, column μ.parts h = k := by
  simp_rw [columnByCount]
  rw [sum_comm]
  refine Eq.trans ?_ (sumParts μ)
  apply sum_congr rfl
  intro j hj
  have hjk := (memSizes μ hj).2
  rw [← sum_filter]
  have HF : ((range k).filter (· < j)) = range j := by
    ext h
    simp only [mem_filter, mem_range]
    omega
  simp [HF, Nat.mul_comm]

private theorem sumColumnsSquare {k : Nat} (μ : Nat.Partition k) :
    ∑ j ∈ sizes μ.parts, μ.parts.count j * columnSum μ.parts j =
      ∑ h ∈ range k, column μ.parts h * column μ.parts h := by
  calc
    _ = ∑ j ∈ sizes μ.parts, ∑ h ∈ range k,
        if h < j then μ.parts.count j * column μ.parts h else 0 := by
      apply sum_congr rfl
      intro j hj
      rw [← sum_filter]
      have hjk := (memSizes μ hj).2
      have HF : ((range k).filter (· < j)) = range j := by
        ext h
        simp only [mem_filter, mem_range]
        omega
      rw [HF, mul_sum]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro h hh
      have H : (∑ j ∈ sizes μ.parts, if h < j then
          μ.parts.count j * column μ.parts h else 0) =
          (∑ j ∈ sizes μ.parts, if h < j then μ.parts.count j else 0) *
            column μ.parts h := by
        rw [sum_mul]
        apply sum_congr rfl
        intro j hj
        split <;> simp_all
      rw [H, ← columnByCount]

abbrev rootShift {k : Nat} (μ : Nat.Partition k) :=
  ∑ h ∈ range k, column μ.parts h * (column μ.parts h - 1)

private theorem rootShiftAdd {k : Nat} (μ : Nat.Partition k) :
    rootShift μ + k = ∑ h ∈ range k, column μ.parts h * column μ.parts h := by
  calc
    rootShift μ + k = rootShift μ + (∑ h ∈ range k, column μ.parts h) :=
      congrArg (rootShift μ + ·) (sumColumns μ).symm
    _ = _ := ?_
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro h hh
  have H (a : Nat) : a * (a - 1) + a = a * a := by
    cases a with
    | zero => simp
    | succ a => simp [Nat.mul_succ]
  exact H _

private theorem widthsTotal {n k : Nat} (μ : Nat.Partition k)
    (hC : ∀ j ∈ sizes μ.parts, 0 ≤ childWidth μ.parts n j) :
    2 * rootShift μ +
        ∑ j ∈ sizes μ.parts, (childWidth μ.parts n j).toNat * μ.parts.count j = n * k := by
  have hp : (∑ j ∈ sizes μ.parts, (μ.parts.count j : Int) * (j : Int)) = (k : Int) := by
    exact_mod_cast sumParts μ
  have hs : (∑ j ∈ sizes μ.parts, (μ.parts.count j : Int) * (columnSum μ.parts j : Int)) =
      ∑ h ∈ range k, (column μ.parts h : Int) * (column μ.parts h : Int) := by
    exact_mod_cast sumColumnsSquare μ
  have hr : ((rootShift μ : Nat) : Int) + (k : Int) =
      ∑ h ∈ range k, (column μ.parts h : Int) * (column μ.parts h : Int) := by
    exact_mod_cast rootShiftAdd μ
  have hw : ((∑ j ∈ sizes μ.parts,
        (childWidth μ.parts n j).toNat * μ.parts.count j : Nat) : Int) =
      ((n : Int) + 2) * (k : Int) -
        2 * (∑ h ∈ range k, (column μ.parts h : Int) * (column μ.parts h : Int)) := by
    push_cast only [Nat.cast_sum, Nat.cast_mul]
    calc
      _ = ∑ j ∈ sizes μ.parts,
          (((n : Int) + 2) * ((μ.parts.count j : Int) * (j : Int)) -
            2 * ((μ.parts.count j : Int) * (columnSum μ.parts j : Int))) := by
        apply sum_congr rfl
        intro j hj
        rw [Int.toNat_of_nonneg (hC j hj)]
        change (((n : Int) + 2) * (j : Int) - 2 * (columnSum μ.parts j : Int)) * _ = _
        ring
      _ = _ := by rw [sum_sub_distrib, ← mul_sum, ← mul_sum, hp, hs]
  have total : (2 : Int) * (rootShift μ : Int) +
      ((∑ j ∈ sizes μ.parts,
        (childWidth μ.parts n j).toNat * μ.parts.count j : Nat) : Int) =
      (n : Int) * k := by
    rw [hw, ← hr]
    ring
  exact_mod_cast total

private theorem childDecrease {n k : Nat} (hk : 2 ≤ k) (μ : Nat.Partition k)
    {j : Nat} (hj : j ∈ sizes μ.parts) (hC : 0 ≤ childWidth μ.parts n j) :
    0 < μ.parts.count j ∧
      (μ.parts.count j < k ∨
        μ.parts.count j = k ∧ (childWidth μ.parts n j).toNat < n) := by
  have hjm := Multiset.mem_toFinset.mp hj
  have hp := Multiset.count_pos.mpr hjm
  have hc := Multiset.count_le_card j μ.parts
  have hcard : μ.parts.card ≤ k := by
    have h := Multiset.sum_map_le_sum_map (s := μ.parts) (fun _ => (1 : Nat)) id
      (fun x hx => μ.parts_pos hx)
    simpa [μ.parts_sum] using h
  refine ⟨hp, ?_⟩
  rcases lt_or_eq_of_le (hc.trans hcard) with hlt | hEq
  · exact Or.inl hlt
  have hj1 : j = 1 := by
    have hv : μ.parts.count j * j ≤ k := by
      calc
        _ ≤ ∑ i ∈ sizes μ.parts, μ.parts.count i * i :=
          single_le_sum (fun i hi => Nat.zero_le _) hj
        _ = _ := sumParts μ
    have hmul : k * j ≤ k * 1 := by simpa [hEq] using hv
    have hle : j ≤ 1 := Nat.le_of_mul_le_mul_left hmul (by omega)
    have := μ.parts_pos hjm
    omega
  refine Or.inr ⟨hEq, ?_⟩
  have hcEq : μ.parts.card = k := by omega
  rw [hj1]
  have hzero : columnSum μ.parts 1 = k := by
    simp only [columnSum, sum_range_one, column]
    rw [Multiset.filter_eq_self.mpr (fun x hx => μ.parts_pos hx), hcEq]
  have hw : childWidth μ.parts n 1 = (n : Int) + 2 - 2 * (k : Int) := by
    simp only [childWidth, hzero, Int.ofNat_eq_natCast, Nat.cast_one, mul_one]
  have hcast : ((childWidth μ.parts n 1).toNat : Int) = childWidth μ.parts n 1 :=
    Int.toNat_of_nonneg (hj1 ▸ hC)
  rw [hw] at hcast
  omega

abbrev WidthsValid {k : Nat} (n : Nat) (μ : Nat.Partition k) :=
  ∀ j ∈ sizes μ.parts, 0 ≤ childWidth μ.parts n j

private abbrev partSize {k : Nat} (μ : Nat.Partition k) :
    Fin (sizes μ.parts).card ↪o Nat :=
  (sizes μ.parts).orderEmbOfFin rfl

private theorem sizeImage {k : Nat} (μ : Nat.Partition k) :
    image (partSize μ) univ = sizes μ.parts :=
  image_orderEmbOfFin_univ (sizes μ.parts) rfl

private theorem sizeMem {k : Nat} (μ : Nat.Partition k) (i : Fin (sizes μ.parts).card) :
    partSize μ i ∈ sizes μ.parts := by
  have h : partSize μ i ∈ image (partSize μ) univ :=
    mem_image_of_mem (partSize μ) (mem_univ i)
  exact (congrArg (fun s : Finset Nat => partSize μ i ∈ s) (sizeImage μ)).mp h

private theorem sizesNonempty {k : Nat} (hk : 0 < k) (μ : Nat.Partition k) :
    (sizes μ.parts).card ≠ 0 := by
  intro h
  have hz := card_eq_zero.mp h
  have hs := sumParts μ
  rw [hz, sum_empty] at hs
  omega

private def leafPartition : Nat.Partition 1 := Nat.Partition.ofSums 1 {1} (by simp)

private def leaf (n : Nat) : Tree :=
  WType.mk (0, n, ⟨1, leafPartition⟩) Fin.elim0

private def node {k : Nat} (n : Nat) (μ : Nat.Partition k)
    (f : Fin (sizes μ.parts).card → Tree) : Tree :=
  WType.mk ((sizes μ.parts).card, n, ⟨k, μ⟩) f

private abbrev WellFormedChildren {k : Nat} (n : Nat) (μ : Nat.Partition k)
    (f : Fin (sizes μ.parts).card → Tree) :=
  ∀ i, valid (f i) (childWidth μ.parts n (partSize μ i)).toNat
    (μ.parts.count (partSize μ i))

private theorem nodeInjective {n k : Nat} :
    Function.Injective (fun p : Σ μ : Nat.Partition k, Fin (sizes μ.parts).card → Tree =>
      node n p.1 p.2) := by
  intro ⟨μ, f⟩ ⟨ν, g⟩ h
  have hh := (WType.equivSigma Branch).injective.eq_iff.mpr h
  change (⟨((sizes μ.parts).card, n, ⟨k, μ⟩), f⟩ : Σ a : Label, Branch a → Tree) =
    ⟨((sizes ν.parts).card, n, ⟨k, ν⟩), g⟩ at hh
  have he : μ = ν := by
    have hl := congrArg Sigma.fst hh
    have hp := congrArg (fun a : Label => a.2.2) hl
    exact (Sigma.mk.inj_iff.mp hp).2.eq
  subst ν
  have hfg := (Sigma.mk.inj_iff.mp hh).2.eq
  cases hfg
  rfl

private theorem validLeaf {n : Nat} (T : Tree) : valid T n 1 ↔ T = leaf n := by
  constructor
  · rcases T with ⟨⟨a, c, ⟨d, μ⟩⟩, f⟩
    have hRule : valid (WType.mk (a, c, ⟨d, μ⟩) f) n 1 ↔
        nodeRule (a, c, ⟨d, μ⟩) (fun i => valid (f i)) n 1 :=
      (KohTreeType n 1 c d a μ f).1
    rw [hRule]
    rintro ⟨rfl, rfl, h⟩
    dsimp only at h
    by_cases ha : a = 0
    · subst a
      simp only [ite_true] at h
      have hμ : μ = leafPartition := Nat.Partition.ext h.2
      subst μ
      congr 1
      funext i
      exact Fin.elim0 i
    · simp [ha] at h
  · rintro rfl
    exact ⟨rfl, rfl, rfl, rfl⟩

private theorem validNode {n k : Nat} (hk : 2 ≤ k) (T : Tree) :
    valid T n k ↔ ∃ (μ : Nat.Partition k) (f : Fin (sizes μ.parts).card → Tree),
      T = node n μ f ∧ WidthsValid n μ ∧ WellFormedChildren n μ f := by
  constructor
  · rcases T with ⟨⟨a, c, ⟨d, μ⟩⟩, f⟩
    have hRule : valid (WType.mk (a, c, ⟨d, μ⟩) f) n k ↔
        nodeRule (a, c, ⟨d, μ⟩) (fun i => valid (f i)) n k :=
      (KohTreeType n k c d a μ f).1
    rw [hRule]
    rintro ⟨rfl, rfl, h⟩
    dsimp only at h
    by_cases ha : a = 0
    · simp [ha] at h
      have he : d = 1 := h.1
      have hd : 2 ≤ d := hk
      omega
    simp only [ite_eq_right ha] at h
    obtain ⟨_, he, hf⟩ := h
    subst a
    refine ⟨μ, f, rfl, ?_, fun i => (hf i).2⟩
    intro j hj
    rw [← sizeImage μ] at hj
    obtain ⟨i, -, rfl⟩ := mem_image.mp hj
    exact (hf i).1
  · rintro ⟨μ, f, rfl, hw, hf⟩
    apply (show valid (node n μ f) n k ↔
        nodeRule ((sizes μ.parts).card, n, ⟨k, μ⟩) (fun i => valid (f i)) n k from
      (KohTreeType n k n k (sizes μ.parts).card μ f).1).mpr
    refine ⟨rfl, rfl, ?_⟩
    dsimp only
    rw [ite_eq_right (sizesNonempty (by omega) μ)]
    exact ⟨hk, rfl, fun i => ⟨hw _ (sizeMem μ i), hf i⟩⟩

private theorem labelsNode {n k : Nat} (hk : 2 ≤ k) (μ : Nat.Partition k)
    (f : Fin (sizes μ.parts).card → Tree) :
    leafLabels (node n μ f) = ∑ i, leafLabels (f i) := by
  change (if (sizes μ.parts).card = 0 then {n} else ∑ i, leafLabels (f i)) = _
  rw [ite_eq_right (sizesNonempty (by omega) μ)]

private def shift (n k : Nat) (T : Tree) : Nat :=
  (n * k - (leafLabels T).sum) / 2

private def weight (n k : Nat) (T : Tree) : Polynomial Rat :=
  X ^ shift n k T * ((leafLabels T).map (fun d => qInteger (d + 1))).prod

private theorem shiftSpec {n k : Nat} {T : Tree} {s : Nat}
    (hs : 2 * s + (leafLabels T).sum = n * k) : shift n k T = s := by
  unfold shift
  omega

private theorem nodeShift {n k : Nat} (hk : 2 ≤ k) (μ : Nat.Partition k)
    (f : Fin (sizes μ.parts).card → Tree) (hw : WidthsValid n μ)
    (s : Fin (sizes μ.parts).card → Nat)
    (hs : ∀ i, 2 * s i + (leafLabels (f i)).sum =
      (childWidth μ.parts n (partSize μ i)).toNat * μ.parts.count (partSize μ i)) :
    2 * (rootShift μ + ∑ i, s i) + (leafLabels (node n μ f)).sum = n * k := by
  -- PPS Proposition 3.4 unwinds the one-step formula. Here the local
  -- column-square identity supplies the shift before the Nat division.
  have h := widthsTotal μ hw
  rw [← sizeImage μ, sum_image (partSize μ).injective.injOn] at h
  simp_rw [← hs, sum_add_distrib, ← mul_sum] at h
  rw [labelsNode hk]
  have hadd (S : Finset (Fin (sizes μ.parts).card)) :
      (∑ i ∈ S, leafLabels (f i)).sum =
        ∑ i ∈ S, (leafLabels (f i)).sum := by
    induction S using Finset.induction_on with
    | empty => simp
    | insert i S hi ih => simp [hi, ih, Multiset.sum_add]
  rw [hadd]
  omega

private theorem weightNode {n k : Nat} (hk : 2 ≤ k) (μ : Nat.Partition k)
    (f : Fin (sizes μ.parts).card → Tree) (hw : WidthsValid n μ)
    (hs : ∀ i, 2 * shift (childWidth μ.parts n (partSize μ i)).toNat
      (μ.parts.count (partSize μ i)) (f i) + (leafLabels (f i)).sum =
      (childWidth μ.parts n (partSize μ i)).toNat * μ.parts.count (partSize μ i)) :
    weight n k (node n μ f) = X ^ rootShift μ * ∏ i,
      weight (childWidth μ.parts n (partSize μ i)).toNat
        (μ.parts.count (partSize μ i)) (f i) := by
  have h := nodeShift hk μ f hw _ hs
  unfold weight
  rw [shiftSpec h, pow_add, prod_mul_distrib, prod_pow_eq_pow_sum, mul_assoc, labelsNode hk]
  congr 2
  have hprod (S : Finset (Fin (sizes μ.parts).card)) :
      ((∑ i ∈ S, leafLabels (f i)).map (fun d => qInteger (d + 1))).prod =
      ∏ i ∈ S, ((leafLabels (f i)).map (fun d => qInteger (d + 1))).prod := by
    induction S using Finset.induction_on with
    | empty => simp
    | insert i S hi ih => simp [hi, ih, Multiset.prod_add]
  exact hprod univ

private theorem gaussianLeaf (n : Nat) : gaussian (n + 1) 1 = qInteger (n + 1) := by
  induction n with
  | zero => simp [gaussian, gaussianInt, qInteger]
  | succ n ih =>
    have ge (m : Nat) : gaussianInt (m + 1) 1 = 1 + X * gaussianInt m 1 := by
      have gz (u : Nat) : gaussianInt u 0 = 1 := by
        cases u <;> rfl
      change gaussianInt m 0 + X ^ 1 * gaussianInt m 1 = _
      rw [gz, pow_one]
    rw [show gaussian (n + 1 + 1) 1 = 1 + X * gaussian (n + 1) 1 by
      simp only [gaussian, ge, Polynomial.map_add, Polynomial.map_one, Polynomial.map_mul,
        Polynomial.map_X]]
    rw [ih]
    unfold qInteger
    calc
      _ = (∑ i ∈ range (n + 1), (X : Polynomial Rat) ^ (i + 1)) + X ^ 0 := by
        simp only [pow_succ', mul_sum, pow_zero, add_comm]
      _ = _ := (sum_range_succ' (fun i => (X : Polynomial Rat) ^ i) (n + 1)).symm

private theorem reindexSizes {k : Nat} {M : Type*} [CommMonoid M] (μ : Nat.Partition k)
    (F : Nat → M) : (∏ j ∈ sizes μ.parts, F j) = ∏ i, F (partSize μ i) := by
  calc
    _ = ∏ j ∈ image (partSize μ) univ, F j := congrArg (fun S => ∏ j ∈ S, F j) (sizeImage μ).symm
    _ = _ := prod_image (partSize μ).injective.injOn

abbrev validPartitions (n k : Nat) : Finset (Nat.Partition k) :=
  univ.filter (WidthsValid n)

abbrev RootIdentity : Prop :=
  ∀ n k : Nat, 2 ≤ k → gaussian (n + k) k =
    ∑ μ ∈ validPartitions n k, X ^ rootShift μ *
      ∏ j ∈ sizes μ.parts,
        gaussian ((childWidth μ.parts n j).toNat + μ.parts.count j) (μ.parts.count j)

private abbrev TreeClaim (n k : Nat) : Prop :=
  ∃ trees : Finset Tree,
    (∀ T, T ∈ trees ↔ valid T n k) ∧
    (∀ T ∈ trees, ∃ s : Nat, 2 * s + (leafLabels T).sum = n * k) ∧
    (RootIdentity → gaussian (n + k) k = ∑ T ∈ trees, weight n k T)

private theorem treeClaimLeaf (n : Nat) : TreeClaim n 1 := by
  classical
  refine ⟨{leaf n}, ?_, ?_, ?_⟩
  · intro T
    simpa only [mem_singleton] using (validLeaf T).symm
  · intro T hT
    have he := mem_singleton.mp hT
    subst T
    exact ⟨0, by change 2 * 0 + ({n} : Multiset Nat).sum = n * 1; simp⟩
  · intro _
    rw [sum_singleton, gaussianLeaf]
    simp [weight, shift, leaf, leafLabels, WType.elim]

private theorem treeClaimNode {n k : Nat} (hk : 2 ≤ k)
    (IH : ∀ μ : Nat.Partition k, WidthsValid n μ →
       ∀ i : Fin (sizes μ.parts).card,
         TreeClaim (childWidth μ.parts n (partSize μ i)).toNat (μ.parts.count (partSize μ i))) :
    TreeClaim n k := by
  classical
  let trees (μ : Nat.Partition k) (i : Fin (sizes μ.parts).card) : Finset Tree :=
    if h : WidthsValid n μ then (IH μ h i).choose else ∅
  have treeSpec (μ : Nat.Partition k) (hw : WidthsValid n μ) (i : Fin (sizes μ.parts).card) :
      (∀ T, T ∈ trees μ i ↔ valid T (childWidth μ.parts n (partSize μ i)).toNat
        (μ.parts.count (partSize μ i))) ∧
      (∀ T ∈ trees μ i, ∃ s : Nat, 2 * s + (leafLabels T).sum =
        (childWidth μ.parts n (partSize μ i)).toNat * μ.parts.count (partSize μ i)) ∧
      (RootIdentity →
        gaussian ((childWidth μ.parts n (partSize μ i)).toNat + μ.parts.count (partSize μ i))
          (μ.parts.count (partSize μ i)) =
            ∑ T ∈ trees μ i, weight (childWidth μ.parts n (partSize μ i)).toNat
              (μ.parts.count (partSize μ i)) T) := by
    simpa only [trees, dite_eq_left hw] using (IH μ hw i).choose_spec
  let choices (μ : Nat.Partition k) := Fintype.piFinset (trees μ)
  let family := (validPartitions n k).sigma choices
  let make (p : Σ μ : Nat.Partition k, Fin (sizes μ.parts).card → Tree) := node n p.1 p.2
  have memFamily (μ : Nat.Partition k) (f : Fin (sizes μ.parts).card → Tree) :
      Sigma.mk μ f ∈ family ↔ WidthsValid n μ ∧ WellFormedChildren n μ f := by
    simp only [family, choices, mem_sigma, mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    exact and_congr_right fun hw => forall_congr' fun i => (treeSpec μ hw i).1 (f i)
  have childShift {μ : Nat.Partition k} {f : Fin (sizes μ.parts).card → Tree}
      (hw : WidthsValid n μ) (hf : f ∈ choices μ) (i : Fin (sizes μ.parts).card) :
      2 * shift (childWidth μ.parts n (partSize μ i)).toNat (μ.parts.count (partSize μ i)) (f i)
        + (leafLabels (f i)).sum =
        (childWidth μ.parts n (partSize μ i)).toNat * μ.parts.count (partSize μ i) := by
    obtain ⟨s, hs⟩ := (treeSpec μ hw i).2.1 (f i) (Fintype.mem_piFinset.mp hf i)
    rw [shiftSpec hs]
    exact hs
  refine ⟨family.image make, ?_, ?_, ?_⟩
  · intro T
    rw [validNode hk]
    constructor
    · intro h
      obtain ⟨⟨μ, f⟩, hm, rfl⟩ := mem_image.mp h
      exact ⟨μ, f, rfl, (memFamily μ f).mp hm⟩
    · rintro ⟨μ, f, rfl, hw, hf⟩
      exact mem_image.mpr ⟨⟨μ, f⟩, (memFamily μ f).mpr ⟨hw, hf⟩, rfl⟩
  · intro T hT
    obtain ⟨⟨μ, f⟩, hm, rfl⟩ := mem_image.mp hT
    have hw := ((memFamily μ f).mp hm).1
    exact ⟨_, nodeShift hk μ f hw _ (childShift hw (mem_sigma.mp hm).2)⟩
  · intro root
    rw [root n k hk, sum_image nodeInjective.injOn]
    change _ = ∑ p ∈ family, weight n k (node n p.1 p.2)
    rw [← sum_sigma' (validPartitions n k) choices (fun μ f => weight n k (node n μ f))]
    apply sum_congr rfl
    intro μ hμ
    have hw := (mem_filter.mp hμ).2
    rw [reindexSizes]
    have hChild (i : Fin (sizes μ.parts).card) := (treeSpec μ hw i).2.2 root
    simp_rw [hChild]
    rw [prod_univ_sum, mul_sum]
    apply sum_congr rfl
    intro f hf
    rw [weightNode hk μ f hw (childShift hw hf)]

-- Article §3 and PPS Definition 3.2 and Proposition 3.4. The induction
-- order is on (k,n): a child can keep k only at the all-ones root, and
-- then its width strictly decreases. This also covers n = 0.
private theorem treeClaim (n k : Nat) (hk : 1 ≤ k) : TreeClaim n k := by
  induction k using Nat.strong_induction_on generalizing n with
  | ind k ihK =>
    induction n using Nat.strong_induction_on with
    | ind n ihN =>
      by_cases h1 : k = 1
      · subst k
        exact treeClaimLeaf n
      have hk2 : 2 ≤ k := by omega
      apply treeClaimNode hk2
      intro μ hw i
      have hm := sizeMem μ i
      obtain ⟨hpos, hlt | ⟨he, hlt⟩⟩ := childDecrease hk2 μ hm (hw _ hm)
      · exact ihK _ hlt _ hpos
      · rw [he]
        exact ihN _ hlt

theorem expansionFromRootIdentity (h : RootIdentity) (n k : Nat) (hk : 1 ≤ k) :
    ∃ trees : Finset Tree,
      (∀ T, T ∈ trees ↔ valid T n k) ∧
      (∀ T ∈ trees, ∃ s : Nat, 2 * s + (leafLabels T).sum = n * k) ∧
      gaussian (n + k) k = ∑ T ∈ trees, weight n k T := by
  obtain ⟨trees, hv, hs, hp⟩ := treeClaim n k hk
  exact ⟨trees, hv, hs, hp h⟩

end
end KohExpansionProof

namespace KohGapProof

-- Zeilberger, "Kathy O'Hara's Constructive Proof of the Unimodality of
-- the Gaussian Polynomials", §7(ii), (i), (iv), (iii), (v)–(vii).
-- https://sites.math.rutgers.edu/~zeilberg/mamarim/mamarimTeX/ohara.tex
-- The bijection and its rank change suffice for the polynomial identity.
-- Step (viii) concerns order preservation and is unnecessary here.
-- Work in the reversed list of successive differences, including the
-- two sentinels. The rightmost maximizing pair is the first adjacent
-- pair summing to m. With preceding gap v, a cut before x has coordinate
-- interval of length m-v-x. At a tight pair this scan stops.
-- In the argument after (10.a), the source has p_a ≤ b−m. For a=b=2
-- and p=(1,2), the spread m is 2 and p_a=2>b−m. The spread constraint
-- b−p_(a−1)≤m gives p_a≥b−m. The local bound below follows directly
-- by summing nonnegative gap slacks.
def Capped (m v : Int) : List Int → Prop
  | [] => 0 ≤ v ∧ v ≤ m
  | x :: xs => 0 ≤ v ∧ v + x ≤ m ∧ Capped m x xs

def tight (m x : Int) : List Int → Bool
  | [] => false
  | y :: _ => decide (x + y = m)

def limit (m v : Int) : List Int → Int
  | [] => m - v
  | x :: xs => m - v - x + if tight m x xs then 0 else limit m x xs

def insertPair (m v r : Int) : List Int → List Int
  | [] => [m - v - r, v + r]
  | x :: xs =>
    if r ≤ m - v - x then (m - v - r) :: (v + r) :: x :: xs
    else x :: insertPair m x (r - (m - v - x)) xs

def erasePair (m v : Int) : List Int → Option (List Int × Int)
  | [] => none
  | x :: xs =>
    if tight m x xs then some (xs.tail, xs.headD 0 - v)
    else (erasePair m x xs).map fun (ys, r) => (x :: ys, m - v - x + r)

def rank : List Int → Int
  | [] => 0
  | _ :: xs => xs.sum + rank xs

theorem capped_prev {m v : Int} {xs : List Int} (h : Capped m v xs) :
    0 ≤ v := by
  cases xs <;> exact h.1

theorem capped_head {m v : Int} {xs : List Int} (h : Capped m v xs) :
    0 ≤ xs.headD 0 ∧ v + xs.headD 0 ≤ m := by
  cases xs with
  | nil => simpa [Capped] using h.2
  | cons x xs => exact ⟨capped_prev h.2.2, h.2.1⟩

theorem capped_mono {m m' v : Int} (hmm : m ≤ m') {xs : List Int} :
    Capped m v xs → Capped m' v xs := by
  induction xs generalizing v with
  | nil => exact fun h => ⟨h.1, h.2.trans hmm⟩
  | cons x xs ih => exact fun h => ⟨h.1, h.2.1.trans hmm, ih h.2.2⟩

theorem limit_nonneg {m v : Int} {xs : List Int} (h : Capped m v xs) :
    0 ≤ limit m v xs := by
  induction xs generalizing v with
  | nil =>
    have hv := h.2
    simp only [limit]
    omega
  | cons x xs ih =>
    have hv := h.2.1
    have hi := ih h.2.2
    simp only [limit]
    split <;> omega

theorem limit_ge_slack {m v : Int} {xs : List Int} (h : Capped m v xs) :
    m - v - xs.headD 0 ≤ limit m v xs := by
  cases xs with
  | nil => simp [limit]
  | cons x xs =>
    have hi := limit_nonneg h.2.2
    simp only [limit, List.headD_cons]
    split <;> omega

theorem tight_false_of_lt {m x : Int} {xs : List Int} (h : x + xs.headD 0 < m) :
    tight m x xs = false := by
  cases xs with
  | nil => rfl
  | cons y ys => simp only [tight, decide_eq_false_iff_not]; exact ne_of_lt h

theorem insert_properties {m v r : Int} {xs : List Int} (hc : Capped m v xs)
    (hr : 0 ≤ r) (hb : r ≤ limit m v xs) :
    let ys := insertPair m v r xs
    Capped m v ys ∧ erasePair m v ys = some (xs, r) ∧
    ys.length = xs.length + 2 ∧ ys.sum = xs.sum + m ∧
    rank ys = rank xs + 2 * xs.sum + v + r ∧
    (0 < r → v + xs.headD 0 < m → v + ys.headD 0 < m) := by
  induction xs generalizing v r with
  | nil =>
    have hv : 0 ≤ v := hc.1
    have hs : r ≤ m - v := hb
    dsimp only [insertPair]
    have hsum : m - v - r + (v + r) = m := by omega
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [Capped]
      omega
    · simp [erasePair, tight, hsum]
    · rfl
    · simp [hsum]
    · simp [rank]
    · simp
      omega
  | cons x xs ih =>
    let s := m - v - x
    have hs : 0 ≤ s := by have := hc.2.1; dsimp [s]; omega
    have hv : 0 ≤ v := hc.1
    have hx := capped_prev hc.2.2
    have hsum : m - v - r + (v + r) = m := by omega
    change
      let ys := if r ≤ s then (m - v - r) :: (v + r) :: x :: xs
        else x :: insertPair m x (r - s) xs
      Capped m v ys ∧ erasePair m v ys = some (x :: xs, r) ∧
      ys.length = (x :: xs).length + 2 ∧ ys.sum = (x :: xs).sum + m ∧
      rank ys = rank (x :: xs) + 2 * (x :: xs).sum + v + r ∧
      (0 < r → v + x < m → v + ys.headD 0 < m)
    dsimp only
    by_cases hcut : r ≤ s
    · rw [ite_eq_left hcut]
      refine ⟨?_, ?_, rfl, ?_, ?_, ?_⟩
      · simp only [Capped]
        refine ⟨hv, ?_, ?_, ?_, ?_, ?_, hc.2.2⟩ <;> dsimp [s] at hcut <;> omega
      · simp [erasePair, tight, hsum]
      · simp only [List.sum_cons]
        omega
      · simp only [rank, List.sum_cons]
        omega
      · simp only [List.headD_cons]
        omega
    · rw [ite_eq_right hcut]
      have hpos : 0 < r - s := by omega
      have ht : tight m x xs = false := by
        cases h : tight m x xs
        · rfl
        · simp only [limit, h, ite_true, add_zero] at hb
          change r ≤ s at hb
          contradiction
      have hnext : r - s ≤ limit m x xs := by
        simp only [limit, ht, Bool.false_eq_true, ite_false] at hb
        change r ≤ s + limit m x xs at hb
        omega
      have hxlt : x + xs.headD 0 < m := by
        cases xs with
        | nil =>
          simp only [limit] at hnext
          simp only [List.headD_nil]
          omega
        | cons y ys =>
          have hh := hc.2.2.2.1
          have hne : x + y ≠ m := by simpa [tight] using ht
          simp only [List.headD_cons]
          omega
      obtain ⟨hi, he, hn, hsu, hR, hlt⟩ := ih hc.2.2 (le_of_lt hpos) hnext
      have ht' := tight_false_of_lt (hlt hpos hxlt)
      refine ⟨⟨hv, hc.2.1, hi⟩, ?_, ?_, ?_, ?_, ?_⟩
      · rw [erasePair, ite_eq_right (by simpa using ht'), he]
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, true_and]
        change s + (r - s) = r
        omega
      · simp only [List.length_cons, hn]
      · simp only [List.sum_cons, hsu]
        omega
      · simp only [rank, hR, hsu, List.sum_cons]
        dsimp [s]
        omega
      · simp only [List.headD_cons]
        exact fun _ h => h

theorem capped_change_prev {m v w : Int} {xs : List Int}
    (hw : 0 ≤ w) (hwv : w ≤ v) (hc : Capped m v xs) :
    Capped m w xs := by
  cases xs with
  | nil => exact ⟨hw, hwv.trans hc.2⟩
  | cons x xs => exact ⟨hw, by have := hc.2.1; omega, hc.2.2⟩

theorem erase_properties {m v r : Int} {xs ys : List Int}
    (hc : Capped m v xs) (he : erasePair m v xs = some (ys, r)) :
    Capped m v ys ∧ 0 ≤ r ∧ limit m v xs = r ∧ r ≤ limit m v ys ∧
    insertPair m v r ys = xs ∧
    (0 < r → v + xs.headD 0 < m → v + ys.headD 0 < m) := by
  induction xs generalizing v r ys with
  | nil => simp [erasePair] at he
  | cons x xs ih =>
    cases xs with
    | nil => simp [erasePair, tight] at he
    | cons z zs =>
      by_cases ht : x + z = m
      · simp only [erasePair, tight, ht, decide_true, ite_true, List.tail_cons,
          List.headD_cons, Option.some.injEq, Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        have hv := hc.1
        have hc' := hc.2.1
        have hz := capped_head hc.2.2.2.2
        have hle : v ≤ z := by omega
        have hy := capped_change_prev hv hle hc.2.2.2.2
        have hslack : z - v ≤ m - v - zs.headD 0 := by omega
        have hsum : m - v - (z - v) = x := by omega
        have hcoord : v + (z - v) = z := by omega
        refine ⟨hy, by omega, ?_, hslack.trans (limit_ge_slack hy), ?_, ?_⟩
        · simp only [limit, tight, ht, decide_true, ite_true]
          omega
        · cases zs with
          | nil => simp only [insertPair, hsum, hcoord]
          | cons y zs =>
            simp only [List.headD_cons] at hslack
            rw [insertPair, ite_eq_left hslack, hsum, hcoord]
        · intro hr _
          omega
      · have ht' : tight m x (z :: zs) = false := by simp [tight, ht]
        rw [erasePair, ite_eq_right (by simp [ht'])] at he
        cases hEx : erasePair m x (z :: zs) with
        | none => simp [hEx] at he
        | some p =>
          obtain ⟨rest, coord⟩ := p
          simp only [hEx, Option.map_some, Option.some.injEq, Prod.mk.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          obtain ⟨hy, hn, hold, hnew, hins, hstrict⟩ := ih hc.2.2 hEx
          have hlt : x + z < m := by have := hc.2.2.2.1; omega
          have hpos : 0 < coord := by
            have hlo := limit_ge_slack hc.2.2
            simp only [List.headD_cons] at hlo
            omega
          have hylt := hstrict hpos hlt
          have hbound := hc.2.1
          have hcut : ¬m - v - x + coord ≤ m - v - x := by omega
          have hadd : m - v - x + coord - (m - v - x) = coord := by omega
          refine ⟨⟨hc.1, hbound, hy⟩, by omega, ?_, ?_, ?_, ?_⟩
          · rw [limit, ite_eq_right (by simp [ht']), hold]
          · simp only [limit, tight_false_of_lt hylt, Bool.false_eq_true, ite_false]
            omega
          · rw [insertPair, ite_eq_right hcut, hadd, hins]
          · simp only [List.headD_cons]
            exact fun _ h => h

theorem erase_none_limit {m v : Int} {xs : List Int}
    (he : erasePair m v xs = none) :
    limit m v xs = m * ((xs.length : Int) + 1) - 2 * xs.sum - v := by
  induction xs generalizing v with
  | nil => simp [limit]
  | cons x xs ih =>
    cases ht : tight m x xs
    · simp only [erasePair, ht, Bool.false_eq_true, ite_false, Option.map_eq_none_iff] at he
      simp only [limit, ht, Bool.false_eq_true, ite_false, ih he, List.length_cons,
        Nat.cast_add, Nat.cast_one, List.sum_cons]
      ring
    · simp [erasePair, ht] at he

theorem erase_none_cap {m : Int} {xs : List Int}
    (hlen : 2 ≤ xs.length) (hc : Capped m 0 xs) (he : erasePair m 0 xs = none) :
    Capped (m - 1) 0 xs := by
  have descend (v : Int) (l : List Int) (hv : v + l.headD 0 < m)
      (hc : Capped m v l) (he : erasePair m v l = none) :
      Capped (m - 1) v l := by
    induction l generalizing v with
    | nil =>
      simp only [List.headD_nil, add_zero] at hv
      exact ⟨hc.1, by omega⟩
    | cons x l ih =>
      have hxt : x + l.headD 0 < m := by
        cases l with
        | nil =>
          simp only [List.headD_nil, add_zero]
          simp only [List.headD_cons] at hv
          have := hc.1
          omega
        | cons y l =>
          have hb := hc.2.2.2.1
          have hn : x + y ≠ m := by
            intro h
            simp [erasePair, tight, h] at he
          simp only [List.headD_cons]
          omega
      have hel : erasePair m x l = none := by
        simpa only [erasePair, tight_false_of_lt hxt, Bool.false_eq_true, ite_false,
          Option.map_eq_none_iff] using he
      have hvl : v + x ≤ m - 1 := by
        simp only [List.headD_cons] at hv
        omega
      exact ⟨hc.1, hvl, ih x hxt hc.2.2 hel⟩
  apply descend 0 xs _ hc he
  rcases xs with _ | ⟨x, _ | ⟨y, zs⟩⟩
  · simp at hlen
  · simp at hlen
  have hn : x + y ≠ m := by
    intro h
    simp [erasePair, tight, h] at he
  have hx := hc.2.2.2.1
  have hy := capped_prev hc.2.2.2.2
  simp only [List.headD_cons, zero_add]
  omega

end KohGapProof

namespace KohGapProof

open Finset Polynomial
open scoped BigOperators
noncomputable section

def histograms : Nat → Nat → Finset (List Int)
  | 0, k => if k = 0 then {[]} else ∅
  | l + 1, k => (range (k + 1)).biUnion fun x =>
    (histograms l (k - x)).image (fun xs => (x : Int) :: xs)

theorem mem_histograms {l k : Nat} {xs : List Int} :
    xs ∈ histograms l k ↔ xs.length = l ∧ xs.sum = (k : Int) ∧ ∀ x ∈ xs, 0 ≤ x := by
  induction l generalizing k xs with
  | zero =>
    cases k with
    | zero => cases xs <;> simp [histograms]
    | succ k =>
      cases xs with
      | nil =>
        simp [histograms]
        omega
      | cons x xs => simp [histograms]
  | succ l ih =>
    constructor
    · intro h
      obtain ⟨x, hx, ht⟩ := mem_biUnion.mp h
      obtain ⟨xs, hs, rfl⟩ := mem_image.mp ht
      have hxk : x ≤ k := Nat.le_of_lt_succ (mem_range.mp hx)
      obtain ⟨hl, hm, ha⟩ := ih.mp hs
      refine ⟨by simp [hl], ?_, ?_⟩
      · simp only [List.sum_cons, hm, Int.ofNat_sub hxk]
        omega
      · intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact Int.natCast_nonneg x
        · exact ha y hy
    · rintro ⟨hl, hm, hpos⟩
      cases xs with
      | nil => simp at hl
      | cons x xs =>
        have hx := hpos x (List.mem_cons_self ..)
        have hxt := Int.toNat_of_nonneg hx
        have hxs : 0 ≤ xs.sum := by
          exact List.sum_nonneg (fun y hy => hpos y (List.mem_cons_of_mem _ hy))
        have hxk : x.toNat ≤ k := by simp only [List.sum_cons] at hm; omega
        refine mem_biUnion.mpr ⟨x.toNat, mem_range.mpr (Nat.lt_succ_of_le hxk), ?_⟩
        refine mem_image.mpr ⟨xs, ih.mpr ⟨by simpa using hl, ?_, ?_⟩, by rw [hxt]⟩
        · rw [Int.ofNat_sub hxk, hxt]
          simp only [List.sum_cons] at hm
          omega
        · exact fun y hy => hpos y (List.mem_cons_of_mem _ hy)

theorem rank_nonneg {xs : List Int} (h : ∀ x ∈ xs, 0 ≤ x) : 0 ≤ rank xs := by
  induction xs with
  | nil => simp [rank]
  | cons x xs ih =>
    have hx : ∀ y ∈ xs, 0 ≤ y := fun y hy => h y (List.mem_cons_of_mem _ hy)
    exact add_nonneg (List.sum_nonneg hx) (ih hx)

def raiseHead : List Int → List Int
  | [] => []
  | x :: xs => (x + 1) :: xs

theorem raiseHead_injective : Function.Injective raiseHead := by
  intro xs ys h
  cases xs <;> cases ys <;> simp_all [raiseHead]

theorem histogramSplit (l k : Nat) :
    histograms (l + 1) (k + 1) =
      (histograms (l + 1) k).image raiseHead ∪ (histograms l (k + 1)).image (0 :: ·) := by
  ext xs
  simp only [mem_union, mem_image]
  rw [mem_histograms]
  constructor
  · rintro ⟨hl, hs, hh⟩
    cases xs with
    | nil => simp at hl
    | cons x xs =>
      have hl' : xs.length = l := by simpa using hl
      have hn : ∀ y ∈ xs, 0 ≤ y := fun y hy => hh y (List.mem_cons_of_mem _ hy)
      by_cases hx : x = 0
      · subst x
        exact Or.inr ⟨xs, mem_histograms.mpr ⟨hl', by simpa using hs, hn⟩, rfl⟩
      · have hxp := hh x (List.mem_cons_self ..)
        refine Or.inl ⟨(x - 1) :: xs, mem_histograms.mpr ⟨hl, ?_, ?_⟩, ?_⟩
        · simp only [List.sum_cons] at hs ⊢
          omega
        · intro y hy
          rcases List.mem_cons.mp hy with rfl | hy
          · omega
          · exact hn y hy
        · simp [raiseHead]
  · rintro (⟨ys, hy, rfl⟩ | ⟨ys, hy, rfl⟩)
    · obtain ⟨hl, hs, hn⟩ := mem_histograms.mp hy
      cases ys with
      | nil => simp at hl
      | cons x xs =>
        refine ⟨hl, ?_, ?_⟩
        · simp only [raiseHead, List.sum_cons, Nat.cast_add, Nat.cast_one] at *
          omega
        · intro y hy
          rcases List.mem_cons.mp hy with rfl | hy
          · have := hn x (List.mem_cons_self ..)
            omega
          · exact hn y (List.mem_cons_of_mem _ hy)
    · obtain ⟨hl, hs, hn⟩ := mem_histograms.mp hy
      refine ⟨by simp [hl], by simp [hs], ?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact le_refl _
      · exact hn y hy

theorem disjointHistogramSplit (l k : Nat) :
    Disjoint ((histograms (l + 1) k).image raiseHead)
      ((histograms l (k + 1)).image (0 :: ·)) := by
  apply disjoint_left.mpr
  intro xs hx hy
  obtain ⟨ys, hys, rfl⟩ := mem_image.mp hx
  obtain ⟨zs, _, hz⟩ := mem_image.mp hy
  obtain ⟨hl, _, hn⟩ := mem_histograms.mp hys
  cases ys with
  | nil => simp at hl
  | cons x xs =>
    have hx := hn x (List.mem_cons_self ..)
    simp only [raiseHead, List.cons.injEq] at hz
    omega

def histogramPoly (l k : Nat) : Polynomial Rat :=
  ∑ xs ∈ histograms l k, (X : Polynomial Rat) ^ (rank xs).toNat

theorem histogramPolySplit (l k : Nat) :
    histogramPoly (l + 1) (k + 1) =
      histogramPoly (l + 1) k + (X : Polynomial Rat) ^ (k + 1) * histogramPoly l (k + 1) := by
  unfold histogramPoly
  rw [histogramSplit, sum_union (disjointHistogramSplit l k),
    sum_image raiseHead_injective.injOn,
    sum_image (show Function.Injective (fun xs : List Int => 0 :: xs) from
      fun _ _ h => (List.cons.inj h).2).injOn, mul_sum]
  congr 1
  · apply sum_congr rfl
    intro xs hx
    cases xs <;> rfl
  · apply sum_congr rfl
    intro xs hx
    have h := (mem_histograms.mp hx).2
    simp only [rank, h.1, Int.toNat_add (Int.natCast_nonneg _) (rank_nonneg h.2),
      Int.toNat_natCast, pow_add]

theorem histogramOne (k : Nat) : histograms 1 k = {[(k : Int)]} := by
  ext xs
  rw [mem_histograms, mem_singleton]
  constructor
  · rintro ⟨hl, hs, _⟩
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hl
    simpa using hs
  · rintro rfl
    simp

theorem histogramZero (l : Nat) : histograms l 0 = {List.replicate l 0} := by
  induction l with
  | zero => simp [histograms]
  | succ l ih =>
    simp [histograms, range_one, ih, List.replicate_succ]

theorem rank_replicate_zero (l : Nat) : rank (List.replicate l 0) = 0 := by
  induction l with
  | zero => rfl
  | succ l ih => simp [List.replicate_succ, rank, ih]

-- The two cases split according to whether the multiplicity of zero vanishes.
-- Removing one zero preserves the rank. Removing an empty zero bin shifts
-- every remaining part up by one, giving the X^k term in the reviewed recursion.
-- This checks the Gaussian normalization by q-Pascal on the actual gap lists.
-- The coefficient enumeration in GaussianRectangleEnumeration applies to the
-- corresponding rectangle after padding. The direct recurrence here avoids
-- transporting that enumeration through padding and transposition.
theorem histogramPoly_eq (gaussianInt : Nat → Nat → Polynomial Int)
    (h0 : ∀ u, gaussianInt u 0 = 1)
    (h00 : ∀ v, gaussianInt 0 (v + 1) = 0)
    (hs : ∀ u v, gaussianInt (u + 1) (v + 1) =
      gaussianInt u v + (X : Polynomial Int) ^ (v + 1) * gaussianInt u (v + 1))
    (n k : Nat) :
    histogramPoly (n + 1) k = Polynomial.map (Int.castRingHom Rat) (gaussianInt (n + k) k) := by
  have hz (u v : Nat) (h : u < v) : gaussianInt u v = 0 := by
    induction u generalizing v with
    | zero =>
      cases v with
      | zero => omega
      | succ v => exact h00 v
    | succ u ih =>
      cases v with
      | zero => omega
      | succ v => rw [hs, ih v (by omega), ih (v + 1) (by omega), mul_zero, add_zero]
  have hd (k : Nat) : gaussianInt k k = 1 := by
    induction k with
    | zero => exact h0 0
    | succ k ih => rw [hs, hz k (k + 1) (by omega), ih, mul_zero, add_zero]
  induction h : n + k using Nat.strong_induction_on generalizing n k with
  | ind u ih =>
    cases n with
    | zero =>
      rw [← h]
      simp [histogramPoly, histogramOne, rank, hd]
    | succ n =>
      cases k with
      | zero => simp [histogramPoly, histogramZero, rank_replicate_zero, h0]
      | succ k =>
        rw [histogramPolySplit]
        have h1 := ih (n + 1 + k) (by omega) (n + 1) k rfl
        have h2 := ih (n + (k + 1)) (by omega) n (k + 1) rfl
        rw [h1, h2]
        have he : n + 1 + (k + 1) = n + (k + 1) + 1 := by omega
        rw [← h, he, hs]
        simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X]
        rw [show n + 1 + k = n + (k + 1) by omega]

end
end KohGapProof

namespace KohGapProof

-- Codes record deletion data in order. Within a fixed spread, the coordinates
-- increase because the coordinate of the next deletion is the current limit.
-- With just one remaining gap of positive mass m, the sole entry (m,0)
-- represents it. This handles the full-deletion convention in Zeilberger §6.
abbrev Code := List (Nat × Int)

def nextValid (m : Nat) (r : Int) : Code → Prop
  | [] => True
  | (m', r') :: _ => m' ≤ m ∧ (m' = m → r ≤ r')

def vacancy (l k m : Nat) : Int := (m : Int) * ((l : Int) + 1) - 2 * (k : Int)

def codeValid (l k : Nat) (cs : Code) : Prop :=
  match cs with
  | [] => k = 0
  | p :: cs =>
    let m := p.1
    let r := p.2
    0 < m ∧ m ≤ k ∧ 0 ≤ r ∧ r ≤ vacancy l k m ∧
    match l with
    | 0 => False
    | 1 => cs = [] ∧ m = k ∧ r = 0
    | a + 2 => codeValid a (k - m) cs ∧ nextValid m r cs
termination_by structural cs

def realize (l : Nat) (cs : Code) : List Int :=
  match cs with
  | [] => List.replicate l 0
  | (m, r) :: cs =>
    match l with
    | 0 => []
    | 1 => [m]
    | a + 2 => insertPair m 0 r (realize a cs)
termination_by structural cs

def codeRank : Code → Int
  | [] => 0
  | (_, r) :: cs => codeRank cs + 2 * ((cs.map Prod.fst).sum : Int) + r

theorem capped_nonneg {m v : Int} {xs : List Int} (hc : Capped m v xs) :
    ∀ x ∈ xs, 0 ≤ x := by
  induction xs generalizing v with
  | nil => simp
  | cons x xs ih =>
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact capped_prev hc.2.2
    · exact ih hc.2.2 y hy

theorem capped_zero (l : Nat) : Capped 0 0 (List.replicate l 0) := by
  induction l with
  | zero => exact ⟨le_rfl, le_rfl⟩
  | succ l ih => exact ⟨le_rfl, by simp, ih⟩

theorem erase_none_of_strict_cap {m v : Int} {xs : List Int} (hc : Capped (m - 1) v xs) :
    erasePair m v xs = none := by
  induction xs generalizing v with
  | nil => rfl
  | cons x xs ih =>
    have ht : tight m x xs = false := by
      apply tight_false_of_lt
      have := (capped_head hc.2.2).2
      omega
    simp only [erasePair, ht, Bool.false_eq_true, ite_false, ih hc.2.2, Option.map_none]

theorem vacancy_change (a k m : Nat) (hm : m ≤ k) :
    vacancy (a + 2) k m = vacancy a (k - m) m := by
  simp only [vacancy, Nat.cast_add, Nat.cast_ofNat, Int.ofNat_sub hm]
  ring

theorem code_sum {l k : Nat} {cs : Code} (hv : codeValid l k cs) :
    (cs.map Prod.fst).sum = k := by
  induction cs generalizing l k with
  | nil => rw [codeValid.eq_def] at hv; exact hv.symm
  | cons pair cs ih =>
    obtain ⟨m, r⟩ := pair
    rw [codeValid.eq_def] at hv
    obtain ⟨_, hm, _, _, h⟩ := hv
    cases l with
    | zero => exact False.elim h
    | succ l =>
      cases l with
      | zero =>
        obtain ⟨rfl, rfl, rfl⟩ := h
        simp
      | succ l =>
        have hs := ih h.1
        simp only [List.map_cons, List.sum_cons, hs]
        omega

theorem limit_virtual (m : Nat) : limit m 0 [m] = 0 := by
  simp [limit, tight]

theorem realize_spec {l k : Nat} {cs : Code} (hv : codeValid l k cs) :
    let xs := realize l cs
    xs ∈ histograms l k ∧ rank xs = codeRank cs ∧
    match cs with
    | [] => Capped 0 0 xs
    | (m,r) :: rest =>
      Capped m 0 xs ∧ limit m 0 xs = r ∧
        (∀ a : Nat, Capped a 0 xs → m ≤ a) ∧
        (∀ j : Nat, l = j + 2 → erasePair m 0 xs = some (realize j rest, r)) := by
  induction cs generalizing l k with
  | nil =>
    rw [codeValid.eq_def] at hv
    subst k
    exact ⟨by rw [histogramZero]; exact Finset.mem_singleton_self _,
      rank_replicate_zero l, capped_zero l⟩
  | cons p cs ih =>
    obtain ⟨m,r⟩ := p
    rw [codeValid.eq_def] at hv
    obtain ⟨hp, hm, hr, hb, h⟩ := hv
    cases l with
    | zero => exact False.elim h
    | succ l =>
      cases l with
      | zero =>
        obtain ⟨rfl, rfl, rfl⟩ := h
        change [↑m] ∈ histograms 1 m ∧ rank [↑m] = codeRank [(m, 0)] ∧
          Capped m 0 [↑m] ∧ limit m 0 [↑m] = 0 ∧
          (∀ a : Nat, Capped a 0 [↑m] → m ≤ a) ∧
          (∀ j : Nat, 1 = j + 2 → _)
        refine ⟨by rw [histogramOne]; exact Finset.mem_singleton_self _,
          by simp [rank, codeRank], ?_, limit_virtual m, ?_, by omega⟩
        · exact ⟨le_rfl, by simp, Int.natCast_nonneg _, le_rfl⟩
        · intro a ha
          exact_mod_cast ha.2.2.2
      | succ l =>
        obtain ⟨hvPrev, hNext⟩ := h
        obtain ⟨hg, hRank, hRest⟩ := ih hvPrev
        let xs := realize l cs
        have hLn : xs.length = l := (mem_histograms.mp hg).1
        have hSum : xs.sum = ((k - m : Nat) : Int) := (mem_histograms.mp hg).2.1
        have hVacancy : r ≤ vacancy l (k - m) m := (vacancy_change l k m hm) ▸ hb
        have prior : Capped m 0 xs ∧ r ≤ limit m 0 xs := by
          cases cs with
          | nil =>
            have hstrict : Capped (↑m - 1) 0 xs := capped_mono (by omega) hRest
            have hEmpty := erase_none_of_strict_cap hstrict
            have hLim := erase_none_limit hEmpty
            refine ⟨capped_mono (by omega) hRest, ?_⟩
            simpa only [hLim, hLn, hSum, vacancy, sub_zero] using hVacancy
          | cons p rs =>
            obtain ⟨m', r'⟩ := p
            obtain ⟨hc', hLim', _, _⟩ := hRest
            obtain ⟨hb', hn'⟩ := hNext
            refine ⟨capped_mono (by omega) hc', ?_⟩
            by_cases he : m' = m
            · subst m'
              rw [hLim']
              exact hn' rfl
            · have hstrict : Capped (↑m - 1) 0 xs := capped_mono (by omega) hc'
              have hLim := erase_none_limit (erase_none_of_strict_cap hstrict)
              simpa only [hLim, hLn, hSum, vacancy, sub_zero] using hVacancy
        obtain ⟨hc, he, hlen, hsum, hrank, _⟩ := insert_properties prior.1 hr prior.2
        have ⟨_, _, hLimit, _, _, _⟩ := erase_properties hc he
        change insertPair m 0 r xs ∈ histograms (l + 1 + 1) k ∧
          rank (insertPair m 0 r xs) = codeRank ((m, r) :: cs) ∧
          Capped m 0 (insertPair m 0 r xs) ∧ limit m 0 (insertPair m 0 r xs) = r ∧
            (∀ a : Nat, Capped a 0 (insertPair m 0 r xs) → m ≤ a) ∧
            (∀ j : Nat, l + 1 + 1 = j + 2 →
              erasePair m 0 (insertPair m 0 r xs) = some (realize j cs, r))
        refine ⟨mem_histograms.mpr ⟨by rw [hlen, hLn], ?_, capped_nonneg hc⟩,
          ?_, hc, hLimit, ?_, ?_⟩
        · rw [hsum, hSum, Int.ofNat_sub hm]
          omega
        · rw [hrank, hRank, hSum]
          simp [codeRank, code_sum hvPrev]
        · intro a ha
          by_contra hma
          have hh : Capped (↑m - 1) 0 (insertPair m 0 r xs) := capped_mono (by omega) ha
          have hn := erase_none_of_strict_cap hh
          rw [he] at hn
          contradiction
        · intro j hj
          have hjl : j = l := by omega
          subst j
          exact he


theorem limit_le_vacancy {m v : Int} {xs : List Int} (hc : Capped m v xs) :
    limit m v xs ≤ m * ((xs.length : Int) + 1) - 2 * xs.sum - v := by
  induction xs generalizing v with
  | nil => simp [limit]
  | cons x xs ih =>
    have h := ih hc.2.2
    have hn := limit_nonneg hc.2.2
    rw [limit]
    have he : m * (((x :: xs).length : Int) + 1) - 2 * (x :: xs).sum - v =
      m - v - x + (m * ((xs.length : Int) + 1) - 2 * xs.sum - x) := by
      simp only [List.length_cons, List.sum_cons, Nat.cast_add, Nat.cast_one]
      ring
    rw [he]
    split <;> omega

theorem capped_of_sum {v : Int} {xs : List Int} (hv : 0 ≤ v) (hx : ∀ x ∈ xs, 0 ≤ x) :
    Capped (v + xs.sum) v xs := by
  induction xs generalizing v with
  | nil => simpa [Capped] using hv
  | cons x xs ih =>
    have hxt : ∀ y ∈ xs, 0 ≤ y := fun y hy => hx _ (List.mem_cons_of_mem _ hy)
    have hxn := hx _ (List.mem_cons_self ..)
    have hs := List.sum_nonneg hxt
    refine ⟨hv, ?_, capped_mono ?_ (ih hxn hxt)⟩ <;> simp only [List.sum_cons] <;> omega

theorem capped_zero_sum {v : Int} {xs : List Int} (hc : Capped 0 v xs) : xs.sum = 0 := by
  induction xs generalizing v with
  | nil => rfl
  | cons x xs ih =>
    have h1 := hc.1
    have h2 := hc.2.1
    have h3 := capped_prev hc.2.2
    have h4 := ih hc.2.2
    simp only [List.sum_cons, h4]
    omega

theorem code_surj {l k : Nat} {xs : List Int} (hx : xs ∈ histograms l k) :
    ∃ cs : Code, codeValid l k cs ∧ realize l cs = xs := by
  induction l using Nat.strong_induction_on generalizing k xs with
  | ind l ih =>
    by_cases hk : k = 0
    · subst k
      rw [histogramZero, Finset.mem_singleton] at hx
      exact ⟨[], by simp [codeValid], by simpa [realize] using hx.symm⟩
    obtain ⟨hLen, hSum, hPos⟩ := mem_histograms.mp hx
    cases l with
    | zero =>
      have he := List.length_eq_zero_iff.mp hLen
      simp [he] at hSum
      omega
    | succ a =>
      cases a with
      | zero =>
        rw [histogramOne, Finset.mem_singleton] at hx
        refine ⟨[(k, 0)], ?_, ?_⟩
        · rw [codeValid.eq_def]
          have hk1 : 0 < k := by omega
          simp only [vacancy, hk1, true_and, le_refl, and_true]
          norm_num
          omega
        · simpa [realize] using hx.symm
      | succ a =>
        classical
        have hck : Capped k 0 xs := by simpa [hSum] using capped_of_sum (v := 0) le_rfl hPos
        let existsCap : ∃ m : Nat, Capped m 0 xs := ⟨k, hck⟩
        let m := Nat.find existsCap
        have hc : Capped m 0 xs := Nat.find_spec existsCap
        have hmk : m ≤ k := Nat.find_min' existsCap hck
        have hm : 0 < m := by
          by_contra hz
          have hzero : m = 0 := by omega
          rw [hzero, Nat.cast_zero] at hc
          have hh := capped_zero_sum hc
          omega
        have hCast : ((m - 1 : Nat) : Int) = (m : Int) - 1 := by
          rw [Int.ofNat_sub (by omega)]
          rfl
        cases he : erasePair m 0 xs with
        | none =>
          have hl : 2 ≤ xs.length := by omega
          have hlower := erase_none_cap hl hc he
          have hM := Nat.find_min' existsCap (m := m - 1) (by simpa [hCast] using hlower)
          change m ≤ m - 1 at hM
          omega
        | some p =>
          obtain ⟨ys, r⟩ := p
          obtain ⟨hcy, hr, hR, hrY, hI, _⟩ := erase_properties hc he
          obtain ⟨_, _, hLen', hSum', _, _⟩ := insert_properties hcy hr hrY
          rw [hI, hLen] at hLen'
          rw [hI, hSum] at hSum'
          have hMem : ys ∈ histograms a (k - m) :=
            mem_histograms.mpr ⟨by omega, by rw [Int.ofNat_sub hmk]; omega, capped_nonneg hcy⟩
          obtain ⟨cs, hv, hEq⟩ := ih a (by omega) hMem
          have hNext : nextValid m r cs := by
            cases cs with
            | nil => trivial
            | cons p rs =>
              obtain ⟨m',r'⟩ := p
              obtain ⟨_, _, _, hLim, hMin, _⟩ := realize_spec hv
              refine ⟨hMin _ (hEq.symm ▸ hcy), ?_⟩
              intro h
              subst m'
              rw [hEq] at hLim
              omega
          refine ⟨(m,r) :: cs, ?_, ?_⟩
          · rw [codeValid.eq_def]
            refine ⟨hm, hmk, hr, ?_, hv, hNext⟩
            have hW := limit_le_vacancy hc
            rw [hR, hLen, hSum, sub_zero] at hW
            exact hW
          · rw [realize, hEq, hI]

theorem code_inj {l k : Nat} {cs ds : Code}
    (hc : codeValid l k cs) (hd : codeValid l k ds)
    (he : realize l cs = realize l ds) : cs = ds := by
  induction l using Nat.strong_induction_on generalizing k cs ds with
  | ind l ih =>
    cases cs with
    | nil =>
      cases ds with
      | nil => rfl
      | cons p ds =>
        obtain ⟨m,r⟩ := p
        rw [codeValid.eq_def] at hc hd
        have hm := hd.1
        have hmk := hd.2.1
        omega
    | cons p cs =>
      obtain ⟨m,r⟩ := p
      cases ds with
      | nil =>
        rw [codeValid.eq_def] at hc hd
        have hm := hc.1
        have hmk := hc.2.1
        omega
      | cons p ds =>
        obtain ⟨m',r'⟩ := p
        obtain ⟨_, _, hCc, _, hCm, hCe⟩ := realize_spec hc
        obtain ⟨_, _, hDc, _, hDm, hDe⟩ := realize_spec hd
        have hM : m = m' := le_antisymm (hCm _ (he.symm ▸ hDc)) (hDm _ (he ▸ hCc))
        subst m'
        rw [codeValid.eq_def] at hc hd
        obtain ⟨_, _, _, _, hc⟩ := hc
        obtain ⟨_, _, _, _, hd⟩ := hd
        cases l with
        | zero => exact False.elim hc
        | succ a =>
          cases a with
          | zero =>
            obtain ⟨rfl, _, rfl⟩ := hc
            obtain ⟨rfl, _, rfl⟩ := hd
            rfl
          | succ a =>
            have hx := hCe a rfl
            rw [he, hDe a rfl] at hx
            obtain ⟨hl, hr⟩ := Prod.mk.inj (Option.some.inj hx)
            subst r'
            exact congrArg ((m,r) :: ·) (ih a (by omega) hd.1 hc.1 hl).symm

end KohGapProof

namespace KohGapProof

def codeOrder (a b : Nat × Int) : Prop :=
  b.1 ≤ a.1 ∧ (b.1 = a.1 → a.2 ≤ b.2)

theorem codeOrder_trans {a b c : Nat × Int} (hab : codeOrder a b) (hbc : codeOrder b c) :
    codeOrder a c := by
  refine ⟨hbc.1.trans hab.1, ?_⟩
  intro hc
  have hab' : b.1 = a.1 := by have := hab.1; have := hbc.1; omega
  have hbc' : c.1 = b.1 := hc.trans hab'.symm
  exact (hab.2 hab').trans (hbc.2 hbc')

theorem pairwise_next {p : Nat × Int} {cs : Code} :
    (p :: cs).Pairwise codeOrder ↔ cs.Pairwise codeOrder ∧ nextValid p.1 p.2 cs := by
  cases cs with
  | nil => simp [nextValid]
  | cons x xs =>
    constructor
    · intro h
      obtain ⟨h₁, h₂⟩ := List.pairwise_cons.mp h
      exact ⟨h₂, h₁ x (List.mem_cons_self ..)⟩
    · rintro ⟨h, hnext⟩
      apply List.pairwise_cons.mpr
      refine ⟨?_, h⟩
      have hx : codeOrder p x := hnext
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hx
      · exact codeOrder_trans hx ((List.pairwise_cons.mp h).1 y hy)

def cutMass (cs : Code) (j : Nat) : Nat :=
  (cs.map fun p => min j p.1).sum

def width (l : Nat) (cs : Code) (j : Nat) : Int :=
  (j : Int) * ((l : Int) + 1) - 2 * (cutMass cs j : Int)

structure ClosedCode (l k : Nat) (cs : Code) : Prop where
  mass : (cs.map Prod.fst).sum = k
  ordered : cs.Pairwise codeOrder
  bounded : ∀ p ∈ cs, 0 < p.1 ∧ 0 ≤ p.2 ∧ p.2 ≤ width l cs p.1

theorem width_drop (l : Nat) {p : Nat × Int} {cs : Code} {j : Nat} (h : j ≤ p.1) :
    width (l + 2) (p :: cs) j = width l cs j := by
  unfold width cutMass
  simp only [List.map_cons, List.sum_cons, min_eq_left h, Nat.cast_add, Nat.cast_ofNat]
  ring

theorem width_head {l k : Nat} {p : Nat × Int} {cs : Code}
    (ho : (p :: cs).Pairwise codeOrder) (hm : ((p :: cs).map Prod.fst).sum = k) :
    width l (p :: cs) p.1 = vacancy l k p.1 := by
  have hMass : cutMass (p :: cs) p.1 = k := by
    unfold cutMass
    rw [← hm]
    congr 1
    apply List.map_congr_left
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · simp
    · exact min_eq_right ((List.pairwise_cons.mp ho).1 q hq).1
  simp only [width, hMass, vacancy]

theorem empty_of_positive_sum_zero {cs : Code} (h : (cs.map Prod.fst).sum = 0)
    (hp : ∀ p ∈ cs, 0 < p.1) : cs = [] := by
  cases cs with
  | nil => rfl
  | cons p cs =>
    have hx := hp p (List.mem_cons_self ..)
    simp only [List.map_cons, List.sum_cons] at h
    omega

theorem closedCode_iff {l k : Nat} {cs : Code} : codeValid l k cs ↔ ClosedCode l k cs := by
  induction cs generalizing l k with
  | nil =>
    rw [codeValid]
    exact ⟨fun h => ⟨h.symm, List.Pairwise.nil, by simp⟩, fun h => h.mass.symm⟩
  | cons p cs ih =>
    rw [codeValid.eq_def]
    dsimp only
    constructor
    · rintro ⟨hp, hpk, hr, hb, ht⟩
      cases l with
      | zero => exact False.elim ht
      | succ a =>
        cases a with
        | zero =>
          obtain ⟨rfl, hm, hr0⟩ := ht
          have ho : [p].Pairwise codeOrder := by simp
          have hmass : ([p].map Prod.fst).sum = k := by simpa using hm
          refine ⟨hmass, ho, ?_⟩
          intro q hq
          have he : q = p := by simpa using hq
          subst q
          rw [width_head ho hmass]
          exact ⟨hp, hr, hb⟩
        | succ a =>
          obtain ⟨hc, hn⟩ := ht
          have hs := ih.mp hc
          have ho := pairwise_next.mpr ⟨hs.ordered, hn⟩
          have hmass : ((p :: cs).map Prod.fst).sum = k := by
            simp only [List.map_cons, List.sum_cons, hs.mass]
            omega
          refine ⟨hmass, ho, ?_⟩
          intro q hq
          rcases List.mem_cons.mp hq with rfl | hq
          · rw [width_head ho hmass]
            exact ⟨hp, hr, hb⟩
          · rw [width_drop a ((List.pairwise_cons.mp ho).1 q hq).1]
            exact hs.bounded q hq
    · intro hs
      have hpk : p.1 ≤ k := by
        have hh := hs.mass
        simp only [List.map_cons, List.sum_cons] at hh
        omega
      have ⟨hp, hr, hb⟩ := hs.bounded p (List.mem_cons_self ..)
      rw [width_head hs.ordered hs.mass] at hb
      refine ⟨hp, hpk, hr, hb, ?_⟩
      cases l with
      | zero =>
        have hp' : (0 : Int) < p.1 := by exact_mod_cast hp
        have hk' : (p.1 : Int) ≤ k := by exact_mod_cast hpk
        simp only [vacancy, Nat.cast_zero, zero_add, mul_one] at hb
        omega
      | succ a =>
        cases a with
        | zero =>
          have hk' : (p.1 : Int) ≤ k := by exact_mod_cast hpk
          have he : p.1 = k := by
            unfold vacancy at hb
            norm_num at hb
            omega
          have hr0 : p.2 = 0 := by
            unfold vacancy at hb
            norm_num [he] at hb
            omega
          have hz : (cs.map Prod.fst).sum = 0 := by
            have hh := hs.mass
            simp only [List.map_cons, List.sum_cons, he] at hh
            omega
          exact ⟨empty_of_positive_sum_zero hz (fun q hq =>
            (hs.bounded q (List.mem_cons_of_mem _ hq)).1), he, hr0⟩
        | succ a =>
          have pp := pairwise_next.mp hs.ordered
          refine ⟨ih.mpr ⟨?_, pp.1, ?_⟩, pp.2⟩
          · have hMass := hs.mass
            simp only [List.map_cons, List.sum_cons] at hMass
            omega
          · intro q hq
            have hh := hs.bounded q (List.mem_cons_of_mem _ hq)
            rw [width_drop a ((List.pairwise_cons.mp hs.ordered).1 q hq).1] at hh
            exact hh

end KohGapProof

namespace KohExpansionProof

open Finset
open KohGapProof
open scoped BigOperators

private theorem columnCons (s : Multiset Nat) (m h : Nat) :
    column (m ::ₘ s) h = (if h < m then 1 else 0) + column s h := by
  by_cases hh : h < m <;> simp [column, hh, add_comm]

theorem columnSum_min (s : Multiset Nat) (j : Nat) :
    columnSum s j = (s.map (min j)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp [columnSum, column]
  | cons m s ih =>
    simp only [columnSum, columnCons, sum_add_distrib]
    change (∑ h ∈ range j, if h < m then (1 : Nat) else 0) + columnSum s j = _
    rw [ih, ← card_filter]
    have hf : (range j).filter (· < m) = range (min j m) := by
      ext h
      simp [lt_min_iff]
    simp [hf]

private def shiftAt (s : Multiset Nat) (k : Nat) : Nat :=
  ∑ h ∈ range k, column s h * (column s h - 1)

private theorem columnInactive {s : Multiset Nat} {m h : Nat}
    (hs : ∀ a ∈ s, a ≤ m) (hh : m ≤ h) : column s h = 0 := by
  unfold column
  have hz : s.filter (fun p => h < p) = 0 := by
    apply Multiset.filter_eq_nil.mpr
    intro a ha
    have := hs a ha
    omega
  simp [hz]

private theorem shiftConsMax {s : Multiset Nat} {m k : Nat} (hm : m ≤ k)
    (hs : ∀ a ∈ s, a ≤ m) :
    shiftAt (m ::ₘ s) k = shiftAt s k + 2 * s.sum := by
  have hx : columnSum s k = s.sum := by
    rw [columnSum_min]
    have hmapped : s.map (min k) = s := by
      calc
        _ = s.map id := Multiset.map_congr rfl (fun x hx => min_eq_right ((hs _ hx).trans hm))
        _ = _ := Multiset.map_id _
    rw [hmapped]
  unfold shiftAt
  conv_rhs => rw [← hx, columnSum, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro h hh
  rw [columnCons]
  by_cases hp : h < m
  · simp only [hp, ite_true]
    have tid (u : Nat) : (1 + u) * (1 + u - 1) = u * (u - 1) + 2 * u := by
      cases u with
      | zero => simp
      | succ u =>
        simp only [Nat.add_sub_cancel, show 1 + (u + 1) - 1 = u + 1 by omega]
        ring
    exact tid _
  · have hz : column s h = 0 := columnInactive hs (by omega)
    simp [hp, hz]

theorem codeRank_shift {cs : Code} (ho : cs.Pairwise codeOrder) (k : Nat)
    (hk : ∀ p ∈ cs, p.1 ≤ k) :
    codeRank cs = (shiftAt (↑(cs.map Prod.fst)) k : Int) + (cs.map Prod.snd).sum := by
  induction cs with
  | nil => simp [codeRank, shiftAt, column]
  | cons p cs ih =>
    obtain ⟨hm, hcs⟩ := List.pairwise_cons.mp ho
    have hpk := hk p (List.mem_cons_self ..)
    have hp : ∀ a ∈ (↑(cs.map Prod.fst) : Multiset Nat), a ≤ p.1 := by
      intro a ha
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp (Multiset.mem_coe.mp ha)
      exact (hm q hq).1
    simp only [codeRank, List.map_cons, List.sum_cons, ← Multiset.cons_coe]
    rw [ih hcs (fun q hq => hk q (List.mem_cons_of_mem _ hq)), shiftConsMax hpk hp]
    push_cast
    rw [Multiset.map_coe, Multiset.sum_coe]
    ring

def codePartition {l k : Nat} (cs : Code) (h : ClosedCode l k cs) : Nat.Partition k where
  parts := ↑(cs.map Prod.fst)
  parts_pos := by
    intro a ha
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp (Multiset.mem_coe.mp ha)
    exact (h.bounded q hq).1
  parts_sum := by simpa using h.mass

theorem codeWidth {l k : Nat} {cs : Code} (h : ClosedCode l k cs) (j : Nat) :
    width l cs j = ((l : Int) + 1) * (j : Int) -
      2 * (columnSum (codePartition cs h).parts j : Int) := by
  unfold width cutMass
  rw [columnSum_min]
  change (j : Int) * ((l : Int) + 1) - 2 * ((cs.map fun p => min j p.1).sum : Int) =
    ((l : Int) + 1) * (j : Int) -
      2 * (((Multiset.map (min j) (↑(cs.map Prod.fst) : Multiset Nat)).sum : Nat) : Int)
  rw [Multiset.map_coe, Multiset.sum_coe, List.map_map]
  simp only [Function.comp_def]
  ring

theorem codePartitionWidths {n k : Nat} {cs : Code} (h : ClosedCode (n + 1) k cs) :
    WidthsValid n (codePartition cs h) := by
  intro j hj
  change j ∈ (↑(cs.map Prod.fst) : Multiset Nat).toFinset at hj
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (Multiset.mem_coe.mp (Multiset.mem_toFinset.mp hj))
  have hw := codeWidth h p.1
  have hc := (h.bounded p hp).2
  change 0 ≤ ((n : Int) + 2) * (p.1 : Int) -
    2 * (columnSum (codePartition cs h).parts p.1 : Int)
  push_cast only [Nat.cast_add, Nat.cast_one] at hw
  rw [← show (n : Int) + 1 + 1 = (n : Int) + 2 by ring, ← hw]
  exact hc.1.trans hc.2

theorem codePartitionRank {l k : Nat} {cs : Code} (h : ClosedCode l k cs) :
    codeRank cs = (rootShift (codePartition cs h) : Int) + (cs.map Prod.snd).sum := by
  apply codeRank_shift h.ordered
  intro p hp
  have hm : p.1 ∈ (codePartition cs h).parts :=
    Multiset.mem_coe.mpr (List.mem_map.mpr ⟨p, hp, rfl⟩)
  have hsum := (codePartition cs h).parts_sum
  have hle := Multiset.le_sum_of_mem hm
  omega

end KohExpansionProof

namespace KohGapProof

open scoped BigOperators
open Finset Polynomial
noncomputable section

-- A rigging is the multiset of the coordinates for a single part size.
-- The i-th gap counts occurrences of coordinate i, including coordinate zero.
def marksOfHist : List Int → Multiset Nat
  | [] => 0
  | x :: xs => Multiset.replicate x.toNat 0 + (marksOfHist xs).map Nat.succ

theorem marksBound {xs : List Int} {a : Nat} (h : a ∈ marksOfHist xs) : a < xs.length := by
  induction xs generalizing a with
  | nil => simp [marksOfHist] at h
  | cons x xs ih =>
    rw [marksOfHist, Multiset.mem_add] at h
    rcases h with h | h
    · have he := Multiset.eq_of_mem_replicate h
      simp [he]
    · obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.mp h
      simpa using ih hb

theorem marksCard {xs : List Int} (hx : ∀ a ∈ xs, 0 ≤ a) :
    ((marksOfHist xs).card : Int) = xs.sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx₀ := hx x (List.mem_cons_self ..)
    have hxs : ∀ a ∈ xs, 0 ≤ a := fun a ha => hx a (List.mem_cons_of_mem _ ha)
    simp only [marksOfHist, Multiset.card_add, Multiset.card_replicate, Multiset.card_map,
      List.sum_cons, Nat.cast_add, Int.toNat_of_nonneg hx₀, ih hxs]

private theorem sumSucc (s : Multiset Nat) :
    (s.map Nat.succ).sum = s.sum + s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, ih]
    omega

theorem marksRank {xs : List Int} (hx : ∀ a ∈ xs, 0 ≤ a) :
    ((marksOfHist xs).sum : Int) = rank xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hxs : ∀ a ∈ xs, 0 ≤ a := fun a ha => hx a (List.mem_cons_of_mem _ ha)
    simp only [marksOfHist, Multiset.sum_add, Multiset.sum_replicate, smul_zero, zero_add,
      sumSucc, Nat.cast_add, marksCard hxs, ih hxs, rank]
    ac_rfl

theorem marksCountZero (x : Int) (xs : List Int) :
    (marksOfHist (x :: xs)).count 0 = x.toNat := by
  simp [marksOfHist]

theorem marksInjective {xs ys : List Int}
    (hx : ∀ a ∈ xs, 0 ≤ a) (hy : ∀ a ∈ ys, 0 ≤ a)
    (hl : xs.length = ys.length) (hm : marksOfHist xs = marksOfHist ys) : xs = ys := by
  induction xs generalizing ys with
  | nil => exact (List.length_eq_zero_iff.mp hl.symm).symm
  | cons x xs ih =>
    cases ys with
    | nil => simp at hl
    | cons y ys =>
      have he := congrArg (Multiset.count 0) hm
      simp only [marksCountZero] at he
      have hx₀ := hx x (List.mem_cons_self ..)
      have hy₀ := hy y (List.mem_cons_self ..)
      have hxy : x = y := by omega
      subst y
      congr 1
      apply ih (fun a ha => hx a (List.mem_cons_of_mem _ ha))
        (fun a ha => hy a (List.mem_cons_of_mem _ ha)) (by simpa using hl)
      simp only [marksOfHist, add_right_inj] at hm
      exact Multiset.map_injective Nat.succ_injective hm

theorem marksSurjective (l : Nat) {s : Multiset Nat} (hs : ∀ a ∈ s, a < l) :
    ∃ xs : List Int, xs.length = l ∧ (∀ a ∈ xs, 0 ≤ a) ∧ marksOfHist xs = s := by
  induction l generalizing s with
  | zero =>
    have he : s = 0 := Multiset.eq_zero_iff_forall_notMem.mpr (fun a ha => (Nat.not_lt_zero a) (hs a ha))
    subst s
    exact ⟨[], rfl, by simp, rfl⟩
  | succ l ih =>
    let positives := s.filter (fun i => 0 < i)
    let smaller := positives.map Nat.pred
    have hsmall : ∀ a ∈ smaller, a < l := by
      intro a ha
      obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.mp ha
      obtain ⟨hbs, hbp⟩ := Multiset.mem_filter.mp hb
      have ht := hs b hbs
      change b - 1 < l
      omega
    obtain ⟨xs, hl, hpos, he⟩ := ih hsmall
    have hsucc : smaller.map Nat.succ = positives := by
      rw [Multiset.map_map]
      calc
        _ = positives.map id := by
          apply Multiset.map_congr rfl
          intro a ha
          have := (Multiset.mem_filter.mp ha).2
          exact Nat.succ_pred_eq_of_pos this
        _ = _ := Multiset.map_id _
    have d : Multiset.replicate (s.count 0) 0 + positives = s := by
      apply Multiset.ext.mpr
      intro a
      by_cases ha : a = 0
      · subst a
        simp [positives]
      · have hpa : 0 < a := Nat.pos_of_ne_zero ha
        have hn : a ∉ Multiset.replicate (s.count 0) (0 : Nat) :=
          fun h => ha (Multiset.eq_of_mem_replicate h)
        simp [positives, hpa, Multiset.count_eq_zero_of_notMem hn]
    refine ⟨(s.count 0 : Int) :: xs, by simp [hl], ?_, ?_⟩
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact Int.natCast_nonneg _
      · exact hpos _ ha
    · simpa only [marksOfHist, Int.toNat_natCast, he, hsucc] using d

def riggings (w d : Nat) : Finset (Multiset Nat) :=
  (histograms (w + 1) d).image marksOfHist

theorem mem_riggings {w d : Nat} {s : Multiset Nat} :
    s ∈ riggings w d ↔ s.card = d ∧ ∀ a ∈ s, a ≤ w := by
  constructor
  · intro h
    obtain ⟨xs, hxs, rfl⟩ := mem_image.mp h
    obtain ⟨hl, hs, hn⟩ := mem_histograms.mp hxs
    refine ⟨by exact_mod_cast (marksCard hn).trans hs, ?_⟩
    intro a ha
    have hb := marksBound ha
    omega
  · rintro ⟨hc, hb⟩
    obtain ⟨xs, hl, hn, rfl⟩ := marksSurjective (w + 1) (fun a ha => Nat.lt_succ_of_le (hb a ha))
    exact mem_image.mpr ⟨xs, mem_histograms.mpr ⟨hl, (marksCard hn).symm.trans (by rw [hc]), hn⟩, rfl⟩

theorem sum_riggings (w d : Nat) :
    ∑ s ∈ riggings w d, (X : Polynomial Rat) ^ s.sum = histogramPoly (w + 1) d := by
  unfold riggings histogramPoly
  rw [sum_image]
  · apply sum_congr rfl
    intro xs hxs
    have hr := marksRank (mem_histograms.mp hxs).2.2
    rw [← hr, Int.toNat_natCast]
  · intro xs hxs ys hys h
    obtain ⟨hl, _, ha⟩ := mem_histograms.mp hxs
    obtain ⟨hl', _, ha'⟩ := mem_histograms.mp hys
    exact marksInjective ha ha' (hl.trans hl'.symm) h

end
end KohGapProof

namespace KohExpansionProof

open KohGapProof Finset Polynomial
open scoped BigOperators
noncomputable section

private instance : IsTrans (Nat × Int) codeOrder := ⟨fun _ _ _ => codeOrder_trans⟩

private instance : Std.Antisymm codeOrder := ⟨fun a b ab ba => by
  have hh := le_antisymm ba.1 ab.1
  exact Prod.ext hh (le_antisymm (ab.2 hh.symm) (ba.2 hh))⟩

private instance : Std.Total codeOrder := ⟨fun a b => by
  rcases lt_trichotomy a.1 b.1 with h | h | h
  · exact Or.inr ⟨le_of_lt h, fun hh => False.elim ((ne_of_lt h) hh)⟩
  · rcases le_total a.2 b.2 with hab | hba
    · exact Or.inl ⟨h.ge, fun _ => hab⟩
    · exact Or.inr ⟨h.le, fun _ => hba⟩
  · exact Or.inl ⟨le_of_lt h, fun hh => False.elim ((ne_of_lt h) hh)⟩⟩

private instance : DecidableRel codeOrder := fun a b =>
  inferInstanceAs (Decidable (b.1 ≤ a.1 ∧ (b.1 = a.1 → a.2 ≤ b.2)))

abbrev PartSizes {k : Nat} (μ : Nat.Partition k) := ↥(sizes μ.parts)
abbrev Marking {k : Nat} (μ : Nat.Partition k) := PartSizes μ → Multiset Nat

def markingChoices (n : Nat) {k : Nat} (μ : Nat.Partition k) : Finset (Marking μ) :=
  Fintype.piFinset fun j : PartSizes μ =>
    riggings (childWidth μ.parts n j).toNat (μ.parts.count (j : Nat))

private def markPair (j : Nat) (t : Multiset Nat) : Multiset (Nat × Int) :=
  t.map fun r : Nat => (j, (r : Int))

private def assemble {k : Nat} (μ : Nat.Partition k) (f : Marking μ) : Multiset (Nat × Int) :=
  ∑ j : PartSizes μ, markPair j (f j)

private def readFiber (s : Multiset (Nat × Int)) (j : Nat) : Multiset Nat :=
  (s.filter (fun p => p.1 = j)).map (fun p => p.2.toNat)

private def assembledCode {k : Nat} (μ : Nat.Partition k) (f : Marking μ) : Code :=
  (assemble μ f).sort codeOrder

private theorem assembledCode_multiset {k : Nat} (μ : Nat.Partition k) (f : Marking μ) :
    (↑(assembledCode μ f) : Multiset (Nat × Int)) = assemble μ f :=
  Multiset.sort_eq _ _

private theorem multisetMapSum {ι α β : Type*} (s : Finset ι)
    (f : ι → Multiset α) (g : α → β) :
    (∑ i ∈ s, f i).map g = ∑ i ∈ s, (f i).map g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [hi, ih, Multiset.map_add]

private theorem filterSum {ι α : Type*} (s : Finset ι)
    (f : ι → Multiset α) (p : α → Prop) [DecidablePred p] :
    (∑ i ∈ s, f i).filter p = ∑ i ∈ s, (f i).filter p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [hi, ih, Multiset.filter_add]

private theorem assembleParts {n k : Nat} {μ : Nat.Partition k} {f : Marking μ}
    (hf : f ∈ markingChoices n μ) : (assemble μ f).map Prod.fst = μ.parts := by
  unfold assemble
  rw [multisetMapSum]
  simp only [markPair, Multiset.map_map, Function.comp_def, Multiset.map_const']
  have hCard (j : PartSizes μ) : (f j).card = μ.parts.count (j : Nat) :=
    (mem_riggings.mp (Fintype.mem_piFinset.mp hf j)).1
  simp_rw [hCard, ← Multiset.nsmul_singleton]
  exact (Finset.sum_coe_sort (sizes μ.parts) (fun j : Nat => μ.parts.count j • ({j} : Multiset Nat))).trans
    (Multiset.toFinset_sum_count_nsmul_eq μ.parts)

private theorem assembledClosed {n k : Nat} {μ : Nat.Partition k} (hw : WidthsValid n μ)
    {f : Marking μ} (hf : f ∈ markingChoices n μ) :
    ClosedCode (n + 1) k (assembledCode μ f) := by
  have hParts : (↑((assembledCode μ f).map Prod.fst) : Multiset Nat) = μ.parts := by
    rw [← Multiset.map_coe, assembledCode_multiset, assembleParts hf]
  refine ⟨by rw [← Multiset.sum_coe, hParts, μ.parts_sum],
    Multiset.pairwise_sort _ _, ?_⟩
  intro p hp
  have ha : p ∈ assemble μ f := by
    rw [← assembledCode_multiset]
    exact Multiset.mem_coe.mpr hp
  obtain ⟨j, -, hj⟩ := Multiset.mem_sum.mp ha
  obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hj
  have hb : r ≤ (childWidth μ.parts n j).toNat := (mem_riggings.mp (Fintype.mem_piFinset.mp hf j)).2 _ hr
  have hC : 0 ≤ childWidth μ.parts n j := hw j j.property
  have hWidth : width (n + 1) (assembledCode μ f) j = childWidth μ.parts n j := by
    unfold width cutMass childWidth
    simp only [Int.ofNat_eq_natCast, Nat.cast_add, Nat.cast_one]
    have hcol : ((List.map (fun p : Nat × Int => min (j : Nat) p.1) (assembledCode μ f)).sum : Int) =
        (columnSum μ.parts j : Int) := by
      rw [columnSum_min]
      calc
        _ = (((↑((assembledCode μ f).map Prod.fst) : Multiset Nat).map (min (j : Nat))).sum : Int) := by
          rw [Multiset.map_coe, Multiset.sum_coe, List.map_map]
          rfl
        _ = _ := congrArg (fun s : Multiset Nat => ((s.map (min (j : Nat))).sum : Int)) hParts
    rw [hcol]
    ring
  refine ⟨μ.parts_pos (Multiset.mem_toFinset.mp j.property), Int.natCast_nonneg _, ?_⟩
  rw [hWidth, ← Int.toNat_of_nonneg hC]
  change (r : Int) ≤ ((childWidth μ.parts n j).toNat : Int)
  exact_mod_cast hb

private theorem assembledPartition {n k : Nat} {μ : Nat.Partition k} (hw : WidthsValid n μ)
    {f : Marking μ} (hf : f ∈ markingChoices n μ) :
    codePartition _ (assembledClosed hw hf) = μ := by
  apply Nat.Partition.ext
  change (↑((assembledCode μ f).map Prod.fst) : Multiset Nat) = μ.parts
  rw [← Multiset.map_coe, assembledCode_multiset, assembleParts hf]

private theorem readAssemble {k : Nat} (μ : Nat.Partition k) (f : Marking μ) (j : PartSizes μ) :
    readFiber (assemble μ f) j = f j := by
  unfold readFiber assemble
  rw [filterSum, sum_eq_single j]
  · have h : (markPair j (f j)).filter (fun p => p.1 = (j : Nat)) = markPair j (f j) := by
      rw [markPair, Multiset.filter_map]
      simp
    rw [h, markPair, Multiset.map_map]
    simp
  · intro i hi hij
    have hne : (i : Nat) ≠ (j : Nat) := fun h => hij (Subtype.ext h)
    simp [markPair, Multiset.filter_map, hne]
  · simp

private theorem sumFibers {s : Multiset (Nat × Int)} {D : Finset Nat}
    (hD : ∀ p ∈ s, p.1 ∈ D) :
    (∑ j : ↥D, s.filter (fun p => p.1 = (j : Nat))) = s := by
  apply Multiset.ext.mpr
  intro p
  have hcount : (∑ j : ↥D, s.filter (fun q => q.1 = (j : Nat))).count p =
      ∑ j : ↥D, (s.filter (fun q => q.1 = (j : Nat))).count p := by
    let countHom : Multiset (Nat × Int) →+ Nat :=
      { toFun := Multiset.count p, map_zero' := rfl, map_add' := by simp }
    exact map_sum countHom _ _
  rw [hcount]
  by_cases hp : p ∈ s
  · let j : ↥D := ⟨p.1, hD p hp⟩
    rw [sum_eq_single j]
    · simp [j]
    · intro i hi hij
      have hne : p.1 ≠ i.val := fun h => hij (Subtype.ext h.symm)
      simp [hne]
    · simp
  · have hz := Multiset.count_eq_zero_of_notMem hp
    simp [Multiset.count_filter, hz]

private theorem assembleRead {s : Multiset (Nat × Int)} {k : Nat} (μ : Nat.Partition k)
    (hPart : s.map Prod.fst = μ.parts) (hn : ∀ p ∈ s, 0 ≤ p.2) :
    assemble μ (fun j => readFiber s j) = s := by
  unfold assemble
  refine Eq.trans ?_ (sumFibers (D := sizes μ.parts) (s := s) (fun p hp => ?_))
  swap
  · apply Multiset.mem_toFinset.mpr
    rw [← hPart]
    exact Multiset.mem_map.mpr ⟨p, hp, rfl⟩
  apply sum_congr rfl
  intro j hj
  unfold markPair readFiber
  rw [Multiset.map_map]
  calc
    _ = (s.filter (fun p => p.1 = (j : Nat))).map id := by
      apply Multiset.map_congr rfl
      intro p hp
      obtain ⟨hs, he⟩ := Multiset.mem_filter.mp hp
      exact Prod.ext he.symm (Int.toNat_of_nonneg (hn p hs))
    _ = _ := Multiset.map_id _

private theorem readCode_mem {n k : Nat} {cs : Code} (h : ClosedCode (n + 1) k cs)
    (μ : Nat.Partition k) (hμ : codePartition cs h = μ) :
    (fun j : PartSizes μ => readFiber (↑cs) j) ∈ markingChoices n μ := by
  apply Fintype.mem_piFinset.mpr
  intro j
  apply mem_riggings.mpr
  have hp : (↑cs : Multiset (Nat × Int)).map Prod.fst = μ.parts :=
    congrArg Nat.Partition.parts hμ
  refine ⟨?_, ?_⟩
  · rw [readFiber, Multiset.card_map]
    calc
      _ = ((↑cs : Multiset (Nat × Int)).map Prod.fst).count (j : Nat) := by
        rw [Multiset.count_eq_card_filter_eq, Multiset.filter_map, Multiset.card_map]
        exact congrArg Multiset.card (Multiset.filter_congr (fun p _ => eq_comm))
      _ = _ := congrArg (Multiset.count (j : Nat)) hp
  · intro r hr
    obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.mp hr
    obtain ⟨hpc, hP⟩ := Multiset.mem_filter.mp hp
    have hb := (h.bounded p (Multiset.mem_coe.mp hpc)).2.2
    have hW := codeWidth h p.1
    have hW' : width (n + 1) cs p.1 = childWidth μ.parts n j := by
      rw [hW, hμ, hP]
      simp only [childWidth, Nat.cast_add, Nat.cast_one, Int.ofNat_eq_natCast]
      ring
    rw [hW'] at hb
    exact Int.toNat_le_toNat hb

private theorem codeListsEqual {cs ds : Code} (hc : cs.Pairwise codeOrder)
    (hd : ds.Pairwise codeOrder) (he : (↑cs : Multiset (Nat × Int)) = (↑ds : Multiset (Nat × Int))) :
    cs = ds :=
  List.Perm.eq_of_pairwise' hc hd (Multiset.coe_eq_coe.mp he)

private theorem assembledCodeRank {n k : Nat} {μ : Nat.Partition k} (hw : WidthsValid n μ)
    {f : Marking μ} (hf : f ∈ markingChoices n μ) :
    codeRank (assembledCode μ f) = (rootShift μ : Int) + ∑ j, ((f j).sum : Int) := by
  rw [codePartitionRank (assembledClosed hw hf), assembledPartition hw hf]
  congr 1
  rw [← Multiset.sum_coe, ← Multiset.map_coe, assembledCode_multiset]
  unfold assemble
  rw [multisetMapSum]
  let sumHom : Multiset Int →+ Int := Multiset.sumAddMonoidHom
  change sumHom _ = _
  rw [map_sum]
  apply sum_congr rfl
  intro j hj
  simp only [sumHom, Multiset.coe_sumAddMonoidHom, markPair, Multiset.map_map, Function.comp_def,
    Nat.cast_multiset_sum]

private theorem histogramGaussian (n k : Nat) : histogramPoly (n + 1) k = gaussian (n + k) k := by
  apply histogramPoly_eq gaussianInt
  · intro u
    cases u <;> rfl
  · intro v
    rfl
  · intro u v
    rfl

private abbrev configurations (n k : Nat) :=
  (validPartitions n k).sigma (markingChoices n)

private def realizeConfiguration {k : Nat} (n : Nat)
    (p : Σ μ : Nat.Partition k, Marking μ) : List Int :=
  realize (n + 1) (assembledCode p.1 p.2)

private theorem configurationValid {n k : Nat} {p : Σ μ : Nat.Partition k, Marking μ}
    (hp : p ∈ configurations n k) : ClosedCode (n + 1) k (assembledCode p.1 p.2) :=
  assembledClosed (mem_filter.mp (mem_sigma.mp hp).1).2 (mem_sigma.mp hp).2

private theorem realizationInjective (n k : Nat) :
    Set.InjOn (realizeConfiguration (k := k) n) ↑(configurations n k) := by
  intro ⟨μ, f⟩ hμ ⟨ν, g⟩ hν he
  have hc := code_inj (closedCode_iff.mpr (configurationValid hμ))
    (closedCode_iff.mpr (configurationValid hν)) he
  have hpf : codePartition (assembledCode μ f) (configurationValid hμ) = μ :=
    assembledPartition (mem_filter.mp (mem_sigma.mp hμ).1).2 (mem_sigma.mp hμ).2
  have hpg : codePartition (assembledCode ν g) (configurationValid hν) = ν :=
    assembledPartition (mem_filter.mp (mem_sigma.mp hν).1).2 (mem_sigma.mp hν).2
  have hpart : μ = ν := by
    apply Nat.Partition.ext
    have hen := congrArg (fun cs : Code => (↑(cs.map Prod.fst) : Multiset Nat)) hc
    exact (congrArg Nat.Partition.parts hpf).symm.trans (hen.trans (congrArg Nat.Partition.parts hpg))
  subst ν
  have hm := congrArg (fun cs : Code => (↑cs : Multiset (Nat × Int))) hc
  rw [assembledCode_multiset, assembledCode_multiset] at hm
  have hfg : f = g := by
    funext j
    rw [← readAssemble μ f j, hm, readAssemble]
  subst g
  rfl

private theorem realizationImage (n k : Nat) :
    (configurations n k).image (realizeConfiguration (k := k) n) = histograms (n + 1) k := by
  ext xs
  constructor
  · intro hx
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hx
    exact (realize_spec (closedCode_iff.mpr (configurationValid hp))).1
  · intro hx
    obtain ⟨cs, hv, he⟩ := code_surj hx
    have hs := closedCode_iff.mp hv
    let μ := codePartition cs hs
    let f : Marking μ := fun j => readFiber (↑cs) j
    have hw : WidthsValid n μ := codePartitionWidths hs
    have hf : f ∈ markingChoices n μ := readCode_mem hs μ rfl
    have ht : (↑(assembledCode μ f) : Multiset (Nat × Int)) = ↑cs := by
      rw [assembledCode_multiset]
      exact assembleRead μ rfl (fun p hp => (hs.bounded p (Multiset.mem_coe.mp hp)).2.1)
    have hc := codeListsEqual (assembledClosed hw hf).ordered hs.ordered ht
    refine mem_image.mpr ⟨⟨μ, f⟩, mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_univ _, hw⟩, hf⟩, ?_⟩
    change realize (n + 1) (assembledCode μ f) = xs
    rw [hc, he]

private theorem termConfiguration {n k : Nat} {μ : Nat.Partition k} (hw : WidthsValid n μ)
    {f : Marking μ} (hf : f ∈ markingChoices n μ) :
    (X : Polynomial Rat) ^ (rank (realizeConfiguration n ⟨μ, f⟩)).toNat =
      X ^ rootShift μ * ∏ j, X ^ (f j).sum := by
  have hspec := (realize_spec (closedCode_iff.mpr (assembledClosed hw hf))).2.1
  change rank (realizeConfiguration n ⟨μ, f⟩) = codeRank (assembledCode μ f) at hspec
  rw [hspec, assembledCodeRank hw hf, ← Nat.cast_sum, ← Nat.cast_add, Int.toNat_natCast,
    pow_add, prod_pow_eq_pow_sum]

-- PPS Theorem 3.1, equation (7). Zeilberger's §7 rank-preserving
-- bijection suffices here. The descending part sizes and increasing
-- coordinates are the successive deletion data, with the single-gap
-- branch accounting for full deletion when the remaining length is odd.
-- The signed width guard corresponds to the nonempty rigging boxes.
theorem rootIdentity : RootIdentity := by
  classical
  intro n k _
  rw [← histogramGaussian, histogramPoly, ← realizationImage n k,
    sum_image (realizationInjective n k)]
  change (∑ p ∈ configurations n k,
    (X : Polynomial Rat) ^ (rank (realizeConfiguration n p)).toNat) = _
  rw [← sum_sigma' (validPartitions n k) (markingChoices n)
    (fun μ f => (X : Polynomial Rat) ^ (rank (realizeConfiguration n ⟨μ, f⟩)).toNat)]
  apply sum_congr rfl
  intro μ hμ
  have hw := (mem_filter.mp hμ).2
  calc
    _ = ∑ f ∈ markingChoices n μ,
        (X : Polynomial Rat) ^ rootShift μ * ∏ j : PartSizes μ, X ^ (f j).sum :=
      sum_congr rfl (fun _ hf => termConfiguration hw hf)
    _ = _ := by
      rw [← mul_sum]
      congr 1
      unfold markingChoices
      rw [← prod_univ_sum
        (fun j : PartSizes μ => riggings (childWidth μ.parts n j).toNat (μ.parts.count (j : Nat)))
        (fun _ t => (X : Polynomial Rat) ^ t.sum)]
      simp_rw [sum_riggings, histogramGaussian]
      exact Finset.prod_coe_sort (sizes μ.parts) (fun j : Nat =>
        gaussian ((childWidth μ.parts n j).toNat + μ.parts.count j) (μ.parts.count j))

end
end KohExpansionProof

theorem KohTreeExpansion : (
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
let qInteger : Nat → Polynomial Rat :=
  fun s => Finset.sum (Finset.range s) (fun i => (Polynomial.X : Polynomial Rat) ^ i)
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
let leafLabels : Tree → Multiset Nat :=
  WType.elim (Multiset Nat) (fun node =>
    if node.1.1 = 0 then {node.1.2.1}
    else Finset.sum (Finset.univ : Finset (Branch node.1)) node.2)
∀ n k : Nat, 1 ≤ k →
  ∃ trees : Finset Tree,
    (∀ T : Tree, T ∈ trees ↔ isKohTree T n k) ∧
    (∀ T ∈ trees, ∃ shift : Nat, 2 * shift + Multiset.sum (leafLabels T) = n * k) ∧
    gaussian (n + k) k =
      Finset.sum trees (fun T =>
        (Polynomial.X : Polynomial Rat) ^ ((n * k - Multiset.sum (leafLabels T)) / 2) *
          Multiset.prod (Multiset.map (fun d => qInteger (d + 1)) (leafLabels T)))
) :=
(by
  -- Article §3 and PPS Proposition 3.4. Apply the proved one-step identity
  -- at each internal node. The lexicographic induction also covers zero width.
  exact KohExpansionProof.expansionFromRootIdentity KohExpansionProof.rootIdentity)

#print axioms KohTreeExpansion

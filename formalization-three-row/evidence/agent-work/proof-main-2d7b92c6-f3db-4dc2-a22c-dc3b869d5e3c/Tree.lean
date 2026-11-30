import FoulkesThreeRow.KohTreeType
import FoulkesThreeRow.GaussianRectangleEnumeration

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

#print axioms KohExpansionProof.expansionFromRootIdentity

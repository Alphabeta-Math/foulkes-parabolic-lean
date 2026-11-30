import Mathlib.GroupTheory.DoubleCoset
import Mathlib.GroupTheory.Perm.ClosureSwap
import TauCeti.RepresentationTheory.Symmetric.FrobeniusCharacteristic
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Bialternant
import TauCeti.RepresentationTheory.Induction.Permutation
import TauCeti.RepresentationTheory.Induction.FiniteDimensional.Adjunction
import TauCeti.GroupTheory.Perm.WreathProduct.Basic
import FoulkesThreeRow.FoulkesPermutationModule

set_option maxHeartbeats 2000000

namespace FoulkesParabolicMatrixSupport

/- The following source port is Ian Xiao's ParabolicDoubleCosetRepresentatives
   and its private support from Alphabeta-Math/mackey-bimodule-diagrams-lean,
   e365e037251b6961dd46aad7dd37066d28745dcf, Proofs/ParabolicDoubleCosetRepresentatives.lean.
   The isolated port replaces two project imports with Mathlib modules and
   checks on the current pin. This file gives the unchanged bodies local names. -/

section
variable {α : Type*} [DecidableEq α] {ι κ : Type*}

private def tableauBlockGroup (D : ι → Finset α) : Subgroup (Equiv.Perm α) :=
  ⨆ i, MonoidHom.range (Equiv.Perm.ofSubtype (p := fun x => x ∈ D i))

/- Proposition 7.3 uses the block products on the finite carrier X. The registered
   Proposition 7.1 supplier, FiniteParabolicIntersectionBlocks, gives an intersection
   equality on ambient Nat. It does not give the block-preserving membership criterion
   on X needed here. Use its disjoint-block and transposition argument on X directly. -/
private theorem tableauBlockGroup_mem [Finite α] (D : ι → Finset α)
    (hd : Pairwise (fun i j => Disjoint (D i) (D j))) (hc : ∀ x, ∃ i, x ∈ D i)
    (p : Equiv.Perm α) :
    p ∈ tableauBlockGroup D ↔ ∀ i x, x ∈ D i → p x ∈ D i := by
  constructor
  · intro hp
    refine Subgroup.iSup_induction _ (C := fun f : Equiv.Perm α =>
      ∀ i x, x ∈ D i → f x ∈ D i) hp ?_ ?_ ?_
    · rintro j _ ⟨g, rfl⟩ i x hx
      by_cases hij : i = j
      · subst j
        exact (Equiv.Perm.ofSubtype_apply_mem_iff_mem g x).mpr hx
      · have h : x ∉ D j := fun h => Finset.disjoint_left.mp (hd hij) hx h
        rwa [Equiv.Perm.ofSubtype_apply_of_not_mem g h]
    · exact fun _ _ hx => hx
    · exact fun f g hf hg i x hx => hf i (g x) (hg i x hx)
  · intro hp
    let swaps : Set (Equiv.Perm α) := {s | ∃ i x y,
      x ∈ D i ∧ y ∈ D i ∧ x ≠ y ∧ s = Equiv.swap x y}
    have hs : ∀ s ∈ swaps, Equiv.Perm.IsSwap s := by
      rintro s ⟨i, x, y, hx, hy, hxy, rfl⟩
      exact ⟨x, y, hxy, rfl⟩
    have hle : Subgroup.closure swaps ≤ tableauBlockGroup D := by
      apply (Subgroup.closure_le _).mpr
      rintro s ⟨i, x, y, hx, hy, hxy, rfl⟩
      apply Subgroup.mem_iSup_of_mem i
      exact ⟨Equiv.swap ⟨x, hx⟩ ⟨y, hy⟩, Equiv.Perm.ofSubtype_swap_eq _ _⟩
    apply hle
    refine (mem_closure_isSwap hs).mpr ⟨Set.toFinite _, fun x => ?_⟩
    apply MulAction.mem_orbit_iff.mpr
    by_cases h : p x = x
    · exact ⟨1, h.symm⟩
    · obtain ⟨i, hi⟩ := hc x
      have hswap : Equiv.swap x (p x) ∈ Subgroup.closure swaps :=
        Subgroup.subset_closure ⟨i, x, p x, hi, hp i x hi, Ne.symm h, rfl⟩
      exact ⟨⟨_, hswap⟩, Equiv.swap_apply_left _ _⟩

private theorem tableauBlockGroup_preserve [Finite α] (D : ι → Finset α)
    (hd : Pairwise (fun i j => Disjoint (D i) (D j))) (hc : ∀ x, ∃ i, x ∈ D i)
    {p : Equiv.Perm α} (hp : p ∈ tableauBlockGroup D) (i : ι) (x : α) :
    p x ∈ D i ↔ x ∈ D i := by
  refine ⟨fun hx => ?_, (tableauBlockGroup_mem D hd hc p).mp hp i x⟩
  have h := (tableauBlockGroup_mem D hd hc p⁻¹).mp
    ((tableauBlockGroup D).inv_mem hp) i (p x) hx
  simpa [Equiv.Perm.inv_def] using h

omit [DecidableEq α] in
private theorem tableauIndex_unique (D : ι → Finset α)
    (hd : Pairwise (fun i j => Disjoint (D i) (D j)))
    {i j : ι} {x : α} (hi : x ∈ D i) (hj : x ∈ D j) : i = j := by
  by_contra h
  exact Finset.disjoint_left.mp (hd h) hi hj

private noncomputable def tableauPartition (D : ι → Finset α)
    (hd : Pairwise (fun i j => Disjoint (D i) (D j))) (hc : ∀ x, ∃ i, x ∈ D i) :
    (Σ i, ↥(D i)) ≃ α :=
  Equiv.ofBijective (fun z => z.2.val) (by
    constructor
    · rintro ⟨i, x⟩ ⟨j, y⟩ hxy
      change x.val = y.val at hxy
      have h : i = j := tableauIndex_unique D hd x.property (hxy.symm ▸ y.property)
      subst j
      exact congrArg (Sigma.mk i) (Subtype.ext hxy)
    · intro x
      obtain ⟨i, hx⟩ := hc x
      exact ⟨⟨i, ⟨x, hx⟩⟩, rfl⟩)

omit [DecidableEq α] in
private theorem tableauPartition_index (D : ι → Finset α)
    (hd : Pairwise (fun i j => Disjoint (D i) (D j))) (hc : ∀ x, ∃ i, x ∈ D i)
    (x : α) (i : ι) : ((tableauPartition D hd hc).symm x).1 = i ↔ x ∈ D i := by
  let z := (tableauPartition D hd hc).symm x
  have hz : z.2.val = x := (tableauPartition D hd hc).apply_symm_apply x
  have hmem : x ∈ D z.1 := hz ▸ z.2.property
  exact ⟨fun h => h ▸ hmem, tableauIndex_unique D hd hmem⟩

private def tableauCell (A : ι → Finset α) (B : κ → Finset α) (p : Equiv.Perm α)
    (i : ι) (j : κ) : Finset α :=
  A i ∩ (B j).map p.toEmbedding

private theorem tableauCell_mem (A : ι → Finset α) (B : κ → Finset α)
    (p : Equiv.Perm α) (i : ι) (j : κ) (x : α) :
    x ∈ tableauCell A B p i j ↔ x ∈ A i ∧ p.symm x ∈ B j := by
  simp only [tableauCell, Finset.mem_inter, Finset.mem_map_equiv]

private theorem tableauCell_card [Fintype κ] [DecidableEq κ]
    (A : ι → Finset α) (B : κ → Finset α)
    (hd : Pairwise (fun i j => Disjoint (B i) (B j))) (hc : ∀ x, ∃ j, x ∈ B j)
    (p : Equiv.Perm α) (i : ι) :
    ∑ j, (tableauCell A B p i j).card = (A i).card := by
  let label := fun x => ((tableauPartition B hd hc).symm (p.symm x)).1
  rw [Finset.card_eq_sum_card_fiberwise (f := label) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)]
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  ext x
  simp only [tableauCell_mem, Finset.mem_filter]
  exact and_congr_right' (tableauPartition_index B hd hc (p.symm x) j).symm

private theorem tableauCell_transport (A : ι → Finset α) (B : κ → Finset α)
    (p q k : Equiv.Perm α)
    (hA : ∀ i x, k x ∈ A i ↔ x ∈ A i)
    (hB : ∀ j x, q.symm (k x) ∈ B j ↔ p.symm x ∈ B j) (i : ι) (j : κ) :
    (tableauCell A B p i j).card = (tableauCell A B q i j).card := by
  let e := k.subtypeEquiv (p := fun x => x ∈ tableauCell A B p i j)
    (q := fun x => x ∈ tableauCell A B q i j) (fun x => by
      simp only [tableauCell_mem, hA, hB])
  simpa only [Fintype.card_coe] using Fintype.card_congr e

private theorem tableauCell_card_symm (A : ι → Finset α) (B : κ → Finset α)
    (p : Equiv.Perm α) (i : ι) (j : κ) :
    (tableauCell A B p i j).card = (tableauCell B A p.symm j i).card := by
  let e := p.symm.subtypeEquiv (p := fun x => x ∈ tableauCell A B p i j)
    (q := fun x => x ∈ tableauCell B A p.symm j i) (fun x => by
      simp only [tableauCell_mem, Equiv.symm_symm, Equiv.apply_symm_apply, and_comm])
  simpa only [Fintype.card_coe] using Fintype.card_congr e

private theorem tableauCount_invariant [Finite α] (A : ι → Finset α) (B : κ → Finset α)
    (hdA : Pairwise (fun i j => Disjoint (A i) (A j))) (hcA : ∀ x, ∃ i, x ∈ A i)
    (hdB : Pairwise (fun i j => Disjoint (B i) (B j))) (hcB : ∀ x, ∃ j, x ∈ B j)
    (p q : Equiv.Perm α)
    (hpq : DoubleCoset.mk (tableauBlockGroup A) (tableauBlockGroup B) p =
      DoubleCoset.mk (tableauBlockGroup A) (tableauBlockGroup B) q) (i : ι) (j : κ) :
    (tableauCell A B p i j).card = (tableauCell A B q i j).card := by
  obtain ⟨k, hk, h, hh, rfl⟩ := DoubleCoset.eq.mp hpq
  apply tableauCell_transport A B p (k * p * h) k (tableauBlockGroup_preserve A hdA hcA hk)
  intro j x
  have he : (k * p * h).symm (k x) = h.symm (p.symm x) := by
    apply (k * p * h).injective
    simp [Equiv.Perm.mul_apply]
  rw [he]
  exact tableauBlockGroup_preserve B hdB hcB ((tableauBlockGroup B).inv_mem hh) j (p.symm x)

private theorem tableauCells_disjoint (A : ι → Finset α) (B : κ → Finset α)
    (hdA : Pairwise (fun i j => Disjoint (A i) (A j)))
    (hdB : Pairwise (fun i j => Disjoint (B i) (B j))) (p : Equiv.Perm α) :
    Pairwise (fun u v : ι × κ =>
      Disjoint (tableauCell A B p u.1 u.2) (tableauCell A B p v.1 v.2)) := by
  intro u v huv
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨hxi, hxj⟩ := (tableauCell_mem A B p u.1 u.2 x).mp hx
  obtain ⟨hyi, hyj⟩ := (tableauCell_mem A B p v.1 v.2 x).mp hy
  exact huv (Prod.ext (tableauIndex_unique A hdA hxi hyi) (tableauIndex_unique B hdB hxj hyj))

private theorem tableauCells_cover (A : ι → Finset α) (B : κ → Finset α)
    (hcA : ∀ x, ∃ i, x ∈ A i) (hcB : ∀ x, ∃ j, x ∈ B j)
    (p : Equiv.Perm α) (x : α) :
    ∃ u : ι × κ, x ∈ tableauCell A B p u.1 u.2 := by
  obtain ⟨i, hi⟩ := hcA x
  obtain ⟨j, hj⟩ := hcB (p.symm x)
  exact ⟨(i, j), (tableauCell_mem A B p i j x).mpr ⟨hi, hj⟩⟩

private theorem tableauCount_injective [Finite α] (A : ι → Finset α) (B : κ → Finset α)
    (hdA : Pairwise (fun i j => Disjoint (A i) (A j))) (hcA : ∀ x, ∃ i, x ∈ A i)
    (hdB : Pairwise (fun i j => Disjoint (B i) (B j))) (hcB : ∀ x, ∃ j, x ∈ B j)
    (p q : Equiv.Perm α) (he : ∀ i j, (tableauCell A B p i j).card =
      (tableauCell A B q i j).card) :
    DoubleCoset.mk (tableauBlockGroup A) (tableauBlockGroup B) p =
      DoubleCoset.mk (tableauBlockGroup A) (tableauBlockGroup B) q := by
  -- Match the two tableaux cell by cell. The bijection of positions fixes row
  -- labels, and transporting it back through the two tableaux fixes column labels.
  let D := fun (f : Equiv.Perm α) (u : ι × κ) => tableauCell A B f u.1 u.2
  let split := fun f => tableauPartition (D f) (tableauCells_disjoint A B hdA hdB f)
    (tableauCells_cover A B hcA hcB f)
  let matchCells : (Σ u, ↥(D p u)) ≃ (Σ u, ↥(D q u)) :=
    Equiv.sigmaCongrRight fun u => Finset.equivOfCardEq (he u.1 u.2)
  let k : Equiv.Perm α := ((split p).symm.trans matchCells).trans (split q)
  have sameCell (u : ι × κ) (x : α) (hx : x ∈ D p u) : k x ∈ D q u := by
    have h := (matchCells ⟨u, ⟨x, hx⟩⟩).2.property
    have hx' : (split p).symm x = ⟨u, ⟨x, hx⟩⟩ :=
      (Equiv.symm_apply_eq (split p)).mpr rfl
    change (matchCells ⟨u, ⟨x, hx⟩⟩).2.val ∈ D q u at h
    change ((split q) (matchCells ((split p).symm x))) ∈ D q u
    rw [hx']
    exact h
  let l : Equiv.Perm α := q⁻¹ * k * p
  have hk : k ∈ tableauBlockGroup A := by
    apply (tableauBlockGroup_mem A hdA hcA k).mpr
    intro i x hx
    obtain ⟨j, hj⟩ := hcB (p.symm x)
    exact ((tableauCell_mem A B q i j _).mp
      (sameCell (i, j) x ((tableauCell_mem A B p i j x).mpr ⟨hx, hj⟩))).1
  have hl : l ∈ tableauBlockGroup B := by
    apply (tableauBlockGroup_mem B hdB hcB l).mpr
    intro j y hy
    obtain ⟨i, hi⟩ := hcA (p y)
    have hmem : p y ∈ D p (i, j) :=
      (tableauCell_mem A B p i j _).mpr ⟨hi, by simpa using hy⟩
    exact ((tableauCell_mem A B q i j _).mp (sameCell (i, j) _ hmem)).2
  exact DoubleCoset.eq.mpr
    ⟨k, hk, l⁻¹, (tableauBlockGroup B).inv_mem hl, by simp [l, mul_assoc]⟩
end

section
variable {α : Type*} [LinearOrder α]

private noncomputable def tableauRank (S : Finset α) (x : ↥S) : Nat :=
  ((Finset.orderIsoOfFin S rfl).symm x).val

private noncomputable def tableauSlice {n : Nat} (S : Finset α)
    (sizes : Fin n → Nat) (hs : ∑ j, sizes j = S.card) :
    (Σ j, Fin (sizes j)) ≃ ↥S :=
  finSigmaFinEquiv.trans (Finset.orderIsoOfFin S hs.symm).toEquiv

private theorem tableauSlice_rank {n : Nat} (S : Finset α)
    (sizes : Fin n → Nat) (hs : ∑ j, sizes j = S.card) (j : Fin n) (k : Fin (sizes j)) :
    tableauRank S (tableauSlice S sizes hs ⟨j, k⟩) =
      (∑ t ∈ Finset.Iio j, sizes t) + k.val := by
  have hv : tableauRank S (tableauSlice S sizes hs ⟨j, k⟩) =
      (finSigmaFinEquiv (n := sizes) ⟨j, k⟩).val := by
    have hr {m : Nat} (h : S.card = m) (u : Fin m) :
        tableauRank S (Finset.orderIsoOfFin S h u) = u.val := by
      subst m
      exact congrArg Fin.val ((Finset.orderIsoOfFin S rfl).symm_apply_apply u)
    exact hr hs.symm _
  rw [hv, finSigmaFinEquiv_apply]
  congr 1
  have hIio : (Finset.univ : Finset (Fin j.val)).map (Fin.castLEEmb j.isLt.le) =
      Finset.Iio j := by
    ext t
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_Iio]
    constructor
    · rintro ⟨u, rfl⟩
      exact u.isLt
    · intro h
      exact ⟨⟨t.val, h⟩, Fin.ext rfl⟩
  rw [← hIio, Finset.sum_map]
  rfl
end

private def tableauFlip {r c : Nat} (R : Fin r → Fin c → Nat) :
    (Σ i, Σ j, Fin (R i j)) ≃ (Σ j, Σ i, Fin (R i j)) where
  toFun z := ⟨z.2.1, z.1, z.2.2⟩
  invFun z := ⟨z.2.1, z.1, z.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

section
variable {α : Type*} [LinearOrder α] [DecidableEq α]

private theorem tableauOrdered {r c : Nat}
    (A : Fin r → Finset α) (B : Fin c → Finset α)
    (hdA : Pairwise (fun i j => Disjoint (A i) (A j))) (hcA : ∀ x, ∃ i, x ∈ A i)
    (hdB : Pairwise (fun i j => Disjoint (B i) (B j))) (hcB : ∀ x, ∃ j, x ∈ B j)
    (R : Fin r → Fin c → Nat) (hr : ∀ i, ∑ j, R i j = (A i).card)
    (hc : ∀ j, ∑ i, R i j = (B j).card) :
    ∃ p : Equiv.Perm α, (∀ i j, (tableauCell A B p i j).card = R i j) ∧
      ∀ (i : Fin r) (j : Fin c) (x : ↥(A i)) (y : ↥(B j)),
        p y.val = x.val ↔ ∃ k : Fin (R i j),
          tableauRank (A i) x = (∑ t ∈ Finset.Iio j, R i t) + k.val ∧
          tableauRank (B j) y = (∑ t ∈ Finset.Iio i, R t j) + k.val := by
  -- Xiao §7.2, step 1: concatenate cells in each ordered row block.
  let rowSlice := fun i => tableauSlice (A i) (R i) (hr i)
  let rows := (Equiv.sigmaCongrRight rowSlice).trans (tableauPartition A hdA hcA)
  -- Step 2: concatenate in each ordered column block. Use the same cell offsets
  -- as for the rows, so matching on the shared coordinate type is order preserving.
  let colSlice := fun j => tableauSlice (B j) (fun i => R i j) (hc j)
  let cols := (tableauFlip R).trans
    ((Equiv.sigmaCongrRight colSlice).trans (tableauPartition B hdB hcB))
  let p : Equiv.Perm α := cols.symm.trans rows
  have forward (z : Σ i, Σ j, Fin (R i j)) : p (cols z) = rows z := by
    simp [p]
  have backward (z : Σ i, Σ j, Fin (R i j)) : p.symm (rows z) = cols z := by
    simp [p]
  have row_mem (z : Σ i, Σ j, Fin (R i j)) : rows z ∈ A z.1 :=
    (rowSlice z.1 z.2).property
  have col_mem (z : Σ i, Σ j, Fin (R i j)) : cols z ∈ B z.2.1 :=
    (colSlice z.2.1 ⟨z.1, z.2.2⟩).property
  have cell_mem (i : Fin r) (j : Fin c) (k : Fin (R i j)) :
      rows ⟨i, j, k⟩ ∈ tableauCell A B p i j := by
    apply (tableauCell_mem A B p i j _).mpr
    refine ⟨row_mem ⟨i, j, k⟩, ?_⟩
    rw [backward]
    exact col_mem ⟨i, j, k⟩
  have coordinates (i : Fin r) (j : Fin c) (x : α) (hx : x ∈ A i)
      (hy : p.symm x ∈ B j) :
      ∃ k : Fin (R i j), rows ⟨i, j, k⟩ = x := by
    obtain ⟨⟨a, b, k⟩, hz⟩ := rows.surjective x
    have ha : a = i := tableauIndex_unique A hdA (row_mem ⟨a, b, k⟩) (hz ▸ hx)
    have hb : b = j := by
      apply tableauIndex_unique B hdB (col_mem ⟨a, b, k⟩)
      rwa [← backward, hz]
    subst a
    subst b
    exact ⟨k, hz⟩
  have rank_injective (S : Finset α) : Function.Injective (tableauRank S) := by
    intro x y hxy
    apply (Finset.orderIsoOfFin S rfl).symm.injective
    exact Fin.ext hxy
  refine ⟨p, ?_, ?_⟩
  · intro i j
    -- Each matrix entry counts exactly the offsets in its cell.
    let f : Fin (R i j) → ↥(tableauCell A B p i j) :=
      fun k => ⟨rows ⟨i, j, k⟩, cell_mem i j k⟩
    have hf : Function.Bijective f := by
      constructor
      · intro a b h
        have hrow : rows ⟨i, j, a⟩ = rows ⟨i, j, b⟩ :=
          congrArg (fun x : ↥(tableauCell A B p i j) => x.val) h
        have hcoords := rows.injective hrow
        have hinner : (⟨j, a⟩ : Σ t, Fin (R i t)) = ⟨j, b⟩ :=
          eq_of_heq (Sigma.mk.inj hcoords).2
        exact eq_of_heq (Sigma.mk.inj hinner).2
      · intro x
        obtain ⟨hi, hj⟩ := (tableauCell_mem A B p i j _).mp x.property
        obtain ⟨k, hk⟩ := coordinates i j x.val hi hj
        exact ⟨k, Subtype.ext hk⟩
    simpa only [Fintype.card_fin, Fintype.card_coe] using
      (Fintype.card_congr (Equiv.ofBijective f hf)).symm
  · intro i j x y
    constructor
    · intro h
      have hxy : p.symm x.val = y.val := (Equiv.symm_apply_eq p).mpr h.symm
      obtain ⟨k, hk⟩ := coordinates i j x.val x.property (hxy ▸ y.property)
      have hk' : cols ⟨i, j, k⟩ = y.val := by rw [← backward, hk, hxy]
      have ex : rowSlice i ⟨j, k⟩ = x := Subtype.ext hk
      have ey : colSlice j ⟨i, k⟩ = y := Subtype.ext hk'
      exact ⟨k, ex ▸ tableauSlice_rank (A i) (R i) (hr i) j k,
        ey ▸ tableauSlice_rank (B j) (fun t => R t j) (hc j) i k⟩
    · rintro ⟨k, hx, hy⟩
      have ex : x = rowSlice i ⟨j, k⟩ := rank_injective _ (hx.trans
        (tableauSlice_rank (A i) (R i) (hr i) j k).symm)
      have ey : y = colSlice j ⟨i, k⟩ := rank_injective _ (hy.trans
        (tableauSlice_rank (B j) (fun t => R t j) (hc j) i k).symm)
      subst x
      subst y
      exact forward ⟨i, j, k⟩
end

private theorem ParabolicDoubleCosetRepresentatives : (∀ (X : Finset Nat) (r c : Nat) (A : Fin r → Finset ↥X) (B : Fin c → Finset ↥X),
  (∀ i, Finset.Nonempty (A i)) →
  (∀ j, Finset.Nonempty (B j)) →
  Pairwise (fun i i' => Disjoint (A i) (A i')) →
  Pairwise (fun j j' => Disjoint (B j) (B j')) →
  (∀ x : ↥X, ∃ i, x ∈ A i) →
  (∀ x : ↥X, ∃ j, x ∈ B j) →
  let G := Equiv.Perm ↥X
  let blockSym := fun S : Finset ↥X =>
    MonoidHom.range (Equiv.Perm.ofSubtype (p := fun x : ↥X => x ∈ S))
  let K : Subgroup G := iSup (fun i => blockSym (A i))
  let H : Subgroup G := iSup (fun j => blockSym (B j))
  let Mat := {R : Fin r → Fin c → Nat //
    (∀ i, Finset.sum Finset.univ (R i) = Finset.card (A i)) ∧
    (∀ j, Finset.sum Finset.univ (fun i => R i j) = Finset.card (B j))}
  let rank := fun (S : Finset ↥X) (x : ↥S) =>
    ((Finset.orderIsoOfFin S rfl).symm x).val
  ∃ classify : DoubleCoset.Quotient (K : Set G) (H : Set G) ≃ Mat,
    (∀ (σ : G) i j, (classify (DoubleCoset.mk K H σ)).val i j =
      Finset.card (A i ∩ Finset.map (Equiv.toEmbedding σ) (B j))) ∧
    ∀ R : Mat, ∃ σ : G,
      DoubleCoset.mk K H σ = classify.symm R ∧
      ∀ (i : Fin r) (j : Fin c) (x : ↥(A i)) (y : ↥(B j)),
        σ y.val = x.val ↔
          ∃ k : Fin (R.val i j),
            rank (A i) x =
              Finset.sum (Finset.Iio j) (fun j' => R.val i j') + k.val ∧
            rank (B j) y =
              Finset.sum (Finset.Iio i) (fun i' => R.val i' j) + k.val) :=
(by
  intro X r c A B _ _ hdA hdB hcA hcB G blockSym K H Mat rank
  -- Xiao, Proposition 7.3 and the two numbered construction steps in §7.2.
  -- The project PDF has this passage on p. 30 and the live PDF on p. 31.
  -- Both give the same classification and ordered matching.
  -- The project records no separate Alphabeta Math proof for this endpoint.
  let count : G → Mat := fun p => ⟨fun i j => (tableauCell A B p i j).card, by
    constructor
    · exact tableauCell_card A B hdB hcB p
    · intro j
      simp_rw [tableauCell_card_symm A B p]
      exact tableauCell_card B A hdA hcA p.symm j⟩
  -- Descend the count to the quotient using the left/right factors in DoubleCoset.eq.
  let onCosets : DoubleCoset.Quotient (K : Set G) (H : Set G) → Mat :=
    Quotient.lift count fun p q hpq =>
      Subtype.ext (funext fun i => funext fun j =>
        tableauCount_invariant A B hdA hcA hdB hcB p q (DoubleCoset.eq''.mpr hpq) i j)
  have chosen (R : Mat) : ∃ p : G, count p = R ∧
      ∀ (i : Fin r) (j : Fin c) (x : ↥(A i)) (y : ↥(B j)),
        p y.val = x.val ↔ ∃ k : Fin (R.val i j),
          rank (A i) x = (∑ t ∈ Finset.Iio j, R.val i t) + k.val ∧
          rank (B j) y = (∑ t ∈ Finset.Iio i, R.val t j) + k.val := by
    obtain ⟨p, hcount, hrank⟩ := tableauOrdered A B hdA hcA hdB hcB R.val R.property.1 R.property.2
    refine ⟨p, ?_, hrank⟩
    apply Subtype.ext
    funext i j
    change (tableauCell A B p i j).card = R.val i j
    exact hcount i j
  have bij : Function.Bijective onCosets := by
    constructor
    · intro a b
      refine Quotient.inductionOn' a (fun p => ?_)
      refine Quotient.inductionOn' b (fun q hpq => ?_)
      exact tableauCount_injective A B hdA hcA hdB hcB p q fun i j =>
        congrArg (fun R : Mat => R.val i j) hpq
    · intro R
      obtain ⟨p, hp, _⟩ := chosen R
      exact ⟨DoubleCoset.mk K H p, hp⟩
  let classify := Equiv.ofBijective onCosets bij
  refine ⟨classify, fun _ _ _ => rfl, fun R => ?_⟩
  obtain ⟨p, hp, hrank⟩ := chosen R
  exact ⟨p, (classify.eq_symm_apply).mpr hp, hrank⟩)

private def parabolicFiber {α ι : Type*} [Fintype α] [DecidableEq ι]
    (f : α → ι) (i : ι) : Finset α :=
  Finset.univ.filter (fun x => f x = i)

@[simp] private theorem parabolicMemFiber {α ι : Type*} [Fintype α] [DecidableEq ι]
    (f : α → ι) (i : ι) (x : α) :
    x ∈ parabolicFiber f i ↔ f x = i := by
  simp [parabolicFiber]

private theorem parabolicFibersDisjoint {α ι κ : Type*} [Fintype α] [DecidableEq κ]
    (f : α → κ) (index : ι → κ) (hinj : Function.Injective index) :
    Pairwise (fun i j => Disjoint (parabolicFiber f (index i)) (parabolicFiber f (index j))) := by
  intro i j hij
  exact Finset.disjoint_left.mpr fun x hx hy =>
    hij (hinj (((parabolicMemFiber f _ x).mp hx).symm.trans ((parabolicMemFiber f _ x).mp hy)))

private theorem parabolicBlockGroupEq {α ι κ : Type*} [Fintype α] [DecidableEq α]
    [DecidableEq κ] (f : α → κ) (index : ι → κ) (hinj : Function.Injective index)
    (hcover : ∀ x, ∃ i, x ∈ parabolicFiber f (index i)) :
    tableauBlockGroup (fun i => parabolicFiber f (index i)) = TauCeti.fiberSubgroup f := by
  ext g
  rw [tableauBlockGroup_mem _ (parabolicFibersDisjoint f index hinj) hcover,
    TauCeti.mem_fiberSubgroup]
  simp only [parabolicMemFiber] at hcover ⊢
  constructor
  · intro h x
    obtain ⟨i, hi⟩ := hcover x
    exact (h i x hi).trans hi.symm
  · exact fun h i x hx => (h x).trans hx

private noncomputable def parabolicCosetCongr {G G' : Type*} [Group G] [Group G']
    (e : G ≃* G') (K P : Subgroup G) (K' P' : Subgroup G')
    (hK : ∀ g : G, e g ∈ K' ↔ g ∈ K) (hP : ∀ g : G, e g ∈ P' ↔ g ∈ P) :
    DoubleCoset.Quotient (K : Set G) (P : Set G) ≃
      DoubleCoset.Quotient (K' : Set G') (P' : Set G') := by
  let forward : DoubleCoset.Quotient (K : Set G) (P : Set G) →
      DoubleCoset.Quotient (K' : Set G') (P' : Set G') :=
    Quotient.lift (fun g => DoubleCoset.mk K' P' (e g)) (fun _ _ h => by
      obtain ⟨k, hk, p, hp, rfl⟩ := DoubleCoset.eq.mp (DoubleCoset.eq''.mpr h)
      exact DoubleCoset.eq.mpr ⟨e k, (hK k).mpr hk, e p, (hP p).mpr hp, by simp⟩)
  refine Equiv.ofBijective forward ⟨?_, ?_⟩
  · intro u v
    refine Quotient.inductionOn₂' u v (fun g g' h => ?_)
    obtain ⟨k', hk', p', hp', he⟩ := DoubleCoset.eq.mp h
    refine DoubleCoset.eq.mpr
      ⟨e.symm k', (hK _).mp (by simpa), e.symm p', (hP _).mp (by simpa), ?_⟩
    simpa using congrArg e.symm he
  · intro u
    refine Quotient.inductionOn' u (fun g => ?_)
    exact ⟨DoubleCoset.mk K P (e.symm g), congrArg (DoubleCoset.mk K' P') (e.apply_symm_apply g)⟩

private theorem parabolicTransportFiber {α β ι : Type*} [Fintype α] [Fintype β]
    [DecidableEq ι] (e : α ≃ β) (f : α → ι) (i : ι) :
    (parabolicFiber f i).map e.toEmbedding = parabolicFiber (f ∘ e.symm) i := by
  ext x
  simp [Finset.mem_map_equiv, Function.comp_apply]

private theorem parabolicTransportCell {α β ι κ : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] [DecidableEq ι] [DecidableEq κ]
    (e : α ≃ β) (f : α → ι) (d : α → κ) (g : Equiv.Perm α) (i : ι) (j : κ) :
    (parabolicFiber (f ∘ e.symm) i ∩
      (parabolicFiber (d ∘ e.symm) j).map (e.permCongr g).toEmbedding).card =
        (parabolicFiber f i ∩ (parabolicFiber d j).map g.toEmbedding).card := by
  have h : e.toEmbedding.trans (e.permCongr g).toEmbedding =
      g.toEmbedding.trans e.toEmbedding := by
    ext x
    simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.permCongr_apply,
      Equiv.symm_apply_apply]
  rw [← parabolicTransportFiber e f, ← parabolicTransportFiber e d, Finset.map_map, h,
    ← Finset.map_map (f := g.toEmbedding) (g := e.toEmbedding),
    ← Finset.map_inter, Finset.card_map]

private noncomputable def parabolicRestrictMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    {r b : Nat} (active : Finset ι) (e : Fin r ≃ ↥active)
    (rowSize : ι → Nat) (hzero : ∀ i ∉ active, rowSize i = 0) (a : Nat) :
    {M : ι → Fin b → Nat // (∀ i, ∑ j, M i j = rowSize i) ∧
        (∀ j, ∑ i, M i j = a)} ≃
      {R : Fin r → Fin b → Nat // (∀ i, ∑ j, R i j = rowSize (e i)) ∧
        (∀ j, ∑ i, R i j = a)} := by
  have sumActive (v : ι → Nat) (hz : ∀ i ∉ active, v i = 0) :
      (∑ i : Fin r, v (e i)) = ∑ i : ι, v i := by
    calc
      _ = ∑ i ∈ active, v i := by
        refine Finset.sum_bij (fun i _ => (e i).val) (fun i _ => (e i).property) ?_ ?_ (by simp)
        · intro i _ k _ hik
          exact e.injective (Subtype.ext hik)
        · intro i hi
          obtain ⟨k, hk⟩ := e.surjective ⟨i, hi⟩
          exact ⟨k, Finset.mem_univ _, congrArg Subtype.val hk⟩
      _ = _ := Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => hz i hi)
  have entryZero (M : ι → Fin b → Nat) (hr : ∀ i, ∑ j, M i j = rowSize i)
      (i : ι) (hi : i ∉ active) (j : Fin b) : M i j = 0 :=
    Nat.eq_zero_of_le_zero (Finset.single_le_sum (fun (k : Fin b) _ => Nat.zero_le (M i k))
      (Finset.mem_univ j) |>.trans_eq ((hr i).trans (hzero i hi)))
  refine Equiv.ofBijective (fun M => ⟨fun i => M.val (e i),
    fun i => M.property.1 (e i), fun j => ?_⟩) ⟨?_, ?_⟩
  · exact (sumActive (fun i => M.val i j)
      (fun i hi => entryZero M.val M.property.1 i hi j)).trans (M.property.2 j)
  · intro M R h
    apply Subtype.ext
    funext i j
    by_cases hi : i ∈ active
    · obtain ⟨k, hk⟩ := e.surjective ⟨i, hi⟩
      have he := congrArg (fun (x : {R : Fin r → Fin b → Nat //
        (∀ i, ∑ j, R i j = rowSize (e i)) ∧ (∀ j, ∑ i, R i j = a)}) => x.val k j) h
      change M.val (e k) j = R.val (e k) j at he
      simpa only [hk] using he
    · rw [entryZero M.val M.property.1 i hi j, entryZero R.val R.property.1 i hi j]
  · intro R
    let M (i : ι) (j : Fin b) : Nat := if hi : i ∈ active then
      R.val (e.symm ⟨i, hi⟩) j else 0
    have hm (i : Fin r) (j : Fin b) : M (e i) j = R.val i j := by
      simp [M, (e i).property]
    refine ⟨⟨M, ?_, ?_⟩, Subtype.ext (funext fun i => funext (hm i))⟩
    · intro i
      by_cases hi : i ∈ active
      · simpa only [M, dite_eq_left hi, e.apply_symm_apply] using R.property.1 (e.symm ⟨i, hi⟩)
      · simp [M, hi, hzero i hi]
    · intro j
      rw [← sumActive (fun i => M i j) (fun i hi => dite_eq_right hi)]
      simpa only [hm] using R.property.2 j

private theorem parabolicOrdered
    {N b a : Nat} (colour : Fin N → Fin 3) (block : Fin N → Fin b)
    (hcol : ∀ j, (parabolicFiber block j).card = a) (ha : 0 < a) :
    let K := TauCeti.fiberSubgroup colour
    let P := TauCeti.fiberSubgroup block
    let Ordered := {M : Fin 3 → Fin b → Nat //
      (∀ i, ∑ j, M i j = (parabolicFiber colour i).card) ∧ (∀ j, ∑ i, M i j = a)}
    ∃ ordered : DoubleCoset.Quotient (K : Set (Equiv.Perm (Fin N))) P ≃ Ordered,
      ∀ (g : Equiv.Perm (Fin N)) i j, (ordered (DoubleCoset.mk K P g)).val i j =
        (parabolicFiber colour i ∩ (parabolicFiber block j).map g.toEmbedding).card := by
  classical
  intro K P Ordered
  -- In Xiao's Proposition 7.3, §7.2 step 1 slices rows by the prescribed
  -- cell sizes, and step 2 slices columns and matches the resulting pieces.
  -- The checked port gives the resulting classification and intersection formula.
  -- Its carrier is a finite subtype of Nat, and it requires nonempty rows
  -- and columns. Transport the carrier and index only occupied colours.
  let X := Finset.range N
  let e : Fin N ≃ ↥X := (Finset.equivFinOfCardEq (Finset.card_range N)).symm
  let active := Finset.univ.filter (fun i : Fin 3 => (parabolicFiber colour i).Nonempty)
  let index : Fin active.card ≃ ↥active := (Finset.equivFinOfCardEq rfl).symm
  let rowIndex (i : Fin active.card) : Fin 3 := (index i).val
  have rowIndexInj : Function.Injective rowIndex := fun _ _ h => index.injective (Subtype.ext h)
  have occupied (i : Fin 3) : i ∈ active ↔ (parabolicFiber colour i).Nonempty := by
    simp [active]
  let A (i : Fin active.card) := parabolicFiber (colour ∘ e.symm) (rowIndex i)
  let B (j : Fin b) := parabolicFiber (block ∘ e.symm) j
  have hAcard (i) : (A i).card = (parabolicFiber colour (rowIndex i)).card := by
    rw [show A i = _ from (parabolicTransportFiber e colour (rowIndex i)).symm, Finset.card_map]
  have hBcard (j) : (B j).card = a := by
    rw [show B j = _ from (parabolicTransportFiber e block j).symm, Finset.card_map, hcol]
  have hAne (i) : (A i).Nonempty := by
    apply Finset.card_pos.mp
    rw [hAcard]
    exact Finset.card_pos.mpr ((occupied _).mp (index i).property)
  have hBne (j) : (B j).Nonempty := Finset.card_pos.mp ((hBcard j).symm ▸ ha)
  have hAcovers (x : ↥X) : ∃ i, x ∈ A i := by
    let i := colour (e.symm x)
    have hi : i ∈ active := (occupied i).mpr ⟨e.symm x, (parabolicMemFiber _ _ _).mpr rfl⟩
    obtain ⟨k, hk⟩ := index.surjective ⟨i, hi⟩
    refine ⟨k, (parabolicMemFiber _ _ _).mpr ?_⟩
    exact (congrArg Subtype.val hk).symm
  have hBcovers (x : ↥X) : ∃ j, x ∈ B j :=
    ⟨block (e.symm x), (parabolicMemFiber _ _ _).mpr rfl⟩
  obtain ⟨classify, hclassify, _⟩ :=
    ParabolicDoubleCosetRepresentatives X active.card b A B hAne hBne
      (parabolicFibersDisjoint _ rowIndex rowIndexInj)
      (parabolicFibersDisjoint _ id Function.injective_id) hAcovers hBcovers
  -- The supplier's block-preservation criterion identifies each transported
  -- subgroup directly with the group preserving the corresponding fibre labels.
  let K' := tableauBlockGroup A
  let P' := tableauBlockGroup B
  have hK (g : Equiv.Perm (Fin N)) : e.permCongr g ∈ K' ↔ g ∈ K := by
    rw [show K' = TauCeti.fiberSubgroup (colour ∘ e.symm) from
      parabolicBlockGroupEq _ rowIndex rowIndexInj hAcovers, TauCeti.mem_fiberSubgroup,
      TauCeti.mem_fiberSubgroup]
    simpa only [Function.comp_apply, Equiv.permCongr_apply, Equiv.symm_apply_apply] using
      (e.symm.surjective.forall (p := fun x => colour (g x) = colour x)).symm
  have hP (g : Equiv.Perm (Fin N)) : e.permCongr g ∈ P' ↔ g ∈ P := by
    rw [show P' = TauCeti.fiberSubgroup (block ∘ e.symm) from
      parabolicBlockGroupEq _ id Function.injective_id hBcovers, TauCeti.mem_fiberSubgroup,
      TauCeti.mem_fiberSubgroup]
    simpa only [Function.comp_apply, Equiv.permCongr_apply, Equiv.symm_apply_apply] using
      (e.symm.surjective.forall (p := fun x => block (g x) = block x)).symm
  let cosets := parabolicCosetCongr (Equiv.permCongrHom e) K P K' P' hK hP
  -- Nonnegative entries force each omitted row to be zero. Restriction and
  -- zero extension preserve both margins, including when some colours are absent.
  have hzero (i : Fin 3) (hi : i ∉ active) : (parabolicFiber colour i).card = 0 := by
    exact Nat.eq_zero_of_not_pos (fun hp => hi ((occupied i).mpr (Finset.card_pos.mp hp)))
  let restrict := parabolicRestrictMatrix (b := b) active index (fun i => (parabolicFiber colour i).card) hzero a
  let margins : {R : Fin active.card → Fin b → Nat //
      (∀ i, ∑ j, R i j = (A i).card) ∧ (∀ j, ∑ i, R i j = (B j).card)} ≃
      {R : Fin active.card → Fin b → Nat //
      (∀ i, ∑ j, R i j = (parabolicFiber colour (rowIndex i)).card) ∧ (∀ j, ∑ i, R i j = a)} :=
    Equiv.subtypeEquivRight (fun R => by simp only [hAcard, hBcard])
  let ordered := (cosets.trans classify).trans (margins.trans restrict.symm)
  refine ⟨ordered, fun g i j => ?_⟩
  by_cases hi : i ∈ active
  · obtain ⟨k, hk⟩ := index.surjective ⟨i, hi⟩
    have he : rowIndex k = i := congrArg Subtype.val hk
    subst i
    have hrestrict := restrict.apply_symm_apply
      (margins (classify (DoubleCoset.mk K' P' (e.permCongr g))))
    have hr := congrFun (congrFun (congrArg Subtype.val hrestrict) k) j
    change (ordered (DoubleCoset.mk K P g)).val (rowIndex k) j = _ at hr
    rw [hr]
    change (classify (DoubleCoset.mk K' P' (e.permCongr g))).val k j = _
    exact (hclassify (e.permCongr g) k j).trans (parabolicTransportCell e colour block g _ _)
  · have hrow := (ordered (DoubleCoset.mk K P g)).property.1 i
    have hentry := Finset.single_le_sum
      (fun (j' : Fin b) _ => Nat.zero_le ((ordered (DoubleCoset.mk K P g)).val i j'))
      (Finset.mem_univ j)
    have hcell := Finset.card_le_card
      (Finset.inter_subset_left (s₁ := parabolicFiber colour i)
        (s₂ := (parabolicFiber block j).map g.toEmbedding))
    exact (Nat.eq_zero_of_le_zero (hentry.trans_eq (hrow.trans (hzero i hi)))).trans
      (Nat.eq_zero_of_le_zero (hcell.trans_eq (hzero i hi))).symm

private theorem parabolicStandardFiberCard {a b N : Nat} (e : Fin b × Fin a ≃ Fin N)
    (j : Fin b) : (parabolicFiber (fun x => (e.symm x).1) j).card = a := by
  let embed : Fin a ↪ Fin N := ⟨fun k => e (j, k),
    fun _ _ h => congrArg Prod.snd (e.injective h)⟩
  have h : Finset.univ.map embed = parabolicFiber (fun x => (e.symm x).1) j := by
    ext x
    rw [Finset.mem_map, parabolicMemFiber]
    constructor
    · rintro ⟨k, _, rfl⟩
      change (e.symm (e (j, k))).1 = j
      rw [e.symm_apply_apply]
    · intro hx
      refine ⟨(e.symm x).2, Finset.mem_univ _, ?_⟩
      change e (j, (e.symm x).2) = x
      rw [← hx, Prod.mk.eta, e.apply_symm_apply]
  rw [← h, Finset.card_map, Finset.card_univ, Fintype.card_fin]

private theorem parabolicWreathRange {a b N : Nat} (e : Fin b × Fin a ≃ Fin N)
    (g : Equiv.Perm (Fin N)) :
    g ∈ ((Equiv.permCongrHom e).toMonoidHom.comp
      (TauCeti.WreathProduct.imprimitiveToPerm (Equiv.Perm (Fin a)) (Fin b) (Fin a))).range ↔
      ∃ t : Equiv.Perm (Fin b), ∀ x, (e.symm (g x)).1 = t (e.symm x).1 := by
  let wreath := TauCeti.WreathProduct.imprimitiveToPerm (Equiv.Perm (Fin a)) (Fin b) (Fin a)
  let conj := e.permCongr
  have rangeIff : g ∈ ((Equiv.permCongrHom e).toMonoidHom.comp wreath).range ↔
      conj.symm g ∈ wreath.range := by
    constructor
    · rintro ⟨w, hw⟩
      change conj (wreath w) = g at hw
      exact ⟨w, conj.injective (hw.trans (conj.apply_symm_apply g).symm)⟩
    · rintro ⟨w, hw⟩
      exact ⟨w, (congrArg conj hw).trans (conj.apply_symm_apply g)⟩
  rw [rangeIff, TauCeti.WreathProduct.mem_range_imprimitiveToPerm_iff]
  change (∃ t : Equiv.Perm (Fin b), ∀ p, (e.symm (g (e p))).1 = t p.1) ↔ _
  constructor
  · rintro ⟨t, ht⟩
    exact ⟨t, fun x => by simpa only [e.apply_symm_apply] using ht (e.symm x)⟩
  · rintro ⟨t, ht⟩
    exact ⟨t, fun p => by simpa only [e.symm_apply_apply] using ht (e p)⟩

private theorem parabolicColumnMap {α ι κ : Type*} [Fintype α] [DecidableEq α]
    [DecidableEq ι] [DecidableEq κ] (colour : α → ι) (block : α → κ)
    (g h : Equiv.Perm α) (t : Equiv.Perm κ) (ht : ∀ x, block (h x) = t (block x))
    (i : ι) (j : κ) :
    (parabolicFiber colour i ∩ (parabolicFiber block j).map (g * h).toEmbedding).card =
      (parabolicFiber colour i ∩ (parabolicFiber block (t j)).map g.toEmbedding).card := by
  have moveBlock : (parabolicFiber block j).map h.toEmbedding = parabolicFiber block (t j) := by
    ext x
    rw [Finset.mem_map_equiv, parabolicMemFiber, parabolicMemFiber]
    rw [← t.injective.eq_iff, ← ht, h.apply_symm_apply]
  have comp : (g * h).toEmbedding = h.toEmbedding.trans g.toEmbedding := rfl
  rw [comp, ← Finset.map_map, moveBlock]

end FoulkesParabolicMatrixSupport

theorem ParabolicIntersectionMatrices : (∀ (a b : Nat), 4 ≤ a → 4 ≤ b →
  let N := a * b
  let L := Fin N
  let G := Equiv.Perm L
  ∀ colour : L → Fin 3,
    let reindex : Fin b × Fin a ≃ L :=
      Equiv.trans finProdFinEquiv (finCongr (Nat.mul_comm b a))
    let block : L → Fin b := fun x => (Equiv.symm reindex x).1
    let K : Subgroup G := TauCeti.fiberSubgroup colour
    let P : Subgroup G := TauCeti.fiberSubgroup block
    let H : Subgroup G :=
      MonoidHom.range (MonoidHom.comp
        (MulEquiv.toMonoidHom (Equiv.permCongrHom reindex))
        (TauCeti.WreathProduct.imprimitiveToPerm (Equiv.Perm (Fin a)) (Fin b) (Fin a)))
    let rows : Fin 3 → Finset L := fun i =>
      Finset.filter (fun x => colour x = i) Finset.univ
    let blocks : Fin b → Finset L := fun j =>
      Finset.filter (fun x => block x = j) Finset.univ
    let Ordered := { M : Fin 3 → Fin b → Nat //
      (∀ i, Finset.sum Finset.univ (M i) = Finset.card (rows i)) ∧
      (∀ j, Finset.sum Finset.univ (fun i => M i j) = a) }
    let columnRel : Setoid Ordered :=
      { r := fun M M' => ∃ τ : Equiv.Perm (Fin b),
          ∀ i j, M.val i (τ j) = M'.val i j
        iseqv := {
          refl := fun _ => ⟨Equiv.refl (Fin b), fun _ _ => rfl⟩
          symm := fun {M _M'} ⟨τ, hτ⟩ =>
            ⟨Equiv.symm τ, fun i j =>
              Eq.trans (Eq.symm (hτ i (Equiv.symm τ j)))
                (congrArg (M.val i) (Equiv.apply_symm_apply τ j))⟩
          trans := fun {_M _M' _M''} ⟨τ, hτ⟩ ⟨υ, hυ⟩ =>
            ⟨Equiv.trans υ τ, fun i j => Eq.trans (hτ i (υ j)) (hυ i j)⟩ } }
    P ≤ H ∧
      ∃ (ordered : DoubleCoset.Quotient (K : Set G) (P : Set G) ≃ Ordered)
        (unordered : DoubleCoset.Quotient (K : Set G) (H : Set G) ≃ Quotient columnRel),
        (∀ (g : G) i j, (ordered (DoubleCoset.mk K P g)).val i j =
          Finset.card (rows i ∩ Finset.map (Equiv.toEmbedding g) (blocks j))) ∧
        (∀ g : G, unordered (DoubleCoset.mk K H g) =
          Quotient.mk columnRel (ordered (DoubleCoset.mk K P g)))) :=
(by
  intro a b ha hb N L G colour reindex block K P H rows blocks Ordered columnRel
  classical
  -- Article §2, paragraph before Lemma 2. For the ordered part apply Xiao's
  -- Proposition 7.3 with both numbered steps of §7.2. The formal adapter
  -- transports the carrier and restores the zero rows of the reviewed matrix.
  have hcol (j : Fin b) : (FoulkesParabolicMatrixSupport.parabolicFiber block j).card = a :=
    FoulkesParabolicMatrixSupport.parabolicStandardFiberCard reindex j
  obtain ⟨ordered, hordered⟩ := FoulkesParabolicMatrixSupport.parabolicOrdered colour block hcol (by omega)
  change ∀ (g : G) i j, (ordered (DoubleCoset.mk K P g)).val i j =
    (rows i ∩ (blocks j).map g.toEmbedding).card at hordered
  -- The preceding registered FoulkesPermutationModule identifies the
  -- permutation representation for this same H. Here only its subgroup
  -- is needed. The wreath range criterion identifies the induced action
  -- on the block labels, which are all represented since a ≥ 4.
  have hH (g : G) : g ∈ H ↔ ∃ t : Equiv.Perm (Fin b),
      ∀ x : L, block (g x) = t (block x) :=
    FoulkesParabolicMatrixSupport.parabolicWreathRange reindex g
  have blockSurj : Function.Surjective block := by
    intro j
    refine ⟨reindex (j, ⟨0, by omega⟩), ?_⟩
    change (reindex.symm (reindex _)).1 = j
    rw [reindex.symm_apply_apply]
  have uniqueTop (g : G) (s t : Equiv.Perm (Fin b))
      (hs : ∀ x : L, block (g x) = s (block x))
      (ht : ∀ x : L, block (g x) = t (block x)) : s = t := by
    apply Equiv.ext
    intro j
    obtain ⟨x, rfl⟩ := blockSurj j
    exact (hs x).symm.trans (ht x)
  let outer (g : H) : Equiv.Perm (Fin b) := Classical.choose ((hH g.val).mp g.property)
  have outer_spec (g : H) (x : L) : block (g.val x) = outer g (block x) :=
    Classical.choose_spec ((hH g.val).mp g.property) x
  let top : H →* Equiv.Perm (Fin b) :=
    { toFun := outer
      map_one' := uniqueTop 1 (outer 1) 1 (outer_spec 1) (fun _ => rfl)
      map_mul' := fun g h => uniqueTop (g.val * h.val) (outer (g * h)) (outer g * outer h)
        (outer_spec (g * h)) (fun x => (outer_spec g (h.val x)).trans
          (congrArg (outer g) (outer_spec h x))) }
  have htop (g : H) (x : L) : block (g.val x) = top g (block x) := outer_spec g x
  have hkernel : P = top.ker.map H.subtype := by
    ext g
    change (g ∈ TauCeti.fiberSubgroup block) ↔ ∃ h : H, h ∈ top.ker ∧ h.val = g
    rw [TauCeti.mem_fiberSubgroup]
    constructor
    · intro hg
      let h : H := ⟨g, (hH g).mpr ⟨1, hg⟩⟩
      exact ⟨h, uniqueTop g (top h) 1 (htop h) hg, rfl⟩
    · rintro ⟨h, hk, rfl⟩ x
      change top h = 1 at hk
      simpa only [hk, Equiv.Perm.one_apply] using htop h x
  have hle : P ≤ H := by
    rw [hkernel]
    rintro _ ⟨h, _, rfl⟩
    exact h.property
  have topSurj : Function.Surjective top := by
    intro t
    let g : G := reindex.permCongr (t.prodCongr (Equiv.refl (Fin a)))
    have hg (x : L) : block (g x) = t (block x) := by
      change (reindex.symm (reindex ((t.prodCongr (Equiv.refl (Fin a))) (reindex.symm x)))).1 =
        t (reindex.symm x).1
      rw [reindex.symm_apply_apply]
      rfl
    let h : H := ⟨g, (hH g).mpr ⟨t, hg⟩⟩
    exact ⟨h, uniqueTop g (top h) t (htop h) hg⟩
  let M (g : G) : Ordered := ordered (DoubleCoset.mk K P g)
  have hright (g : G) (h : H) (i : Fin 3) (j : Fin b) :
      (M (g * h.val)).val i j = (M g).val i (top h j) := by
    change (ordered (DoubleCoset.mk K P (g * h.val))).val i j =
      (ordered (DoubleCoset.mk K P g)).val i (top h j)
    rw [hordered, hordered]
    exact FoulkesParabolicMatrixSupport.parabolicColumnMap colour block g h.val (top h) (htop h) i j
  have hleft (g k : G) (hk : k ∈ K) : M (k * g) = M g := by
    exact congrArg ordered (DoubleCoset.mk_mem_mul (H := K) (K := P) ⟨k, hk⟩ g)
  have coarsen {g g' : G} (h : DoubleCoset.mk K P g = DoubleCoset.mk K P g') :
      DoubleCoset.mk K H g = DoubleCoset.mk K H g' := by
    obtain ⟨k, hk, p, hp, rfl⟩ := DoubleCoset.eq.mp h
    exact DoubleCoset.eq.mpr ⟨k, hk, p, hle hp, rfl⟩
  -- The article's forgetting-column-order step descends via the block
  -- action. For the reverse implication, lift a column permutation and
  -- apply the ordered equivalence after right multiplication by that lift.
  have sameColumns (g g' : G) :
      DoubleCoset.mk K H g = DoubleCoset.mk K H g' ↔ columnRel.r (M g) (M g') := by
    constructor
    · intro hg
      obtain ⟨k, hk, h, hh, rfl⟩ := DoubleCoset.eq.mp hg
      refine ⟨top ⟨h, hh⟩, fun i j => ?_⟩
      rw [mul_assoc, hleft _ k hk]
      exact (hright g ⟨h, hh⟩ i j).symm
    · rintro ⟨t, ht⟩
      obtain ⟨h, hh⟩ := topSurj t
      have eqM : M (g * h.val) = M g' := by
        apply Subtype.ext
        funext i j
        exact (hright g h i j).trans (by rw [hh]; exact ht i j)
      exact (DoubleCoset.mk_mul_mem (H := K) h g).symm.trans
        (coarsen (ordered.injective eqM))
  let forget : DoubleCoset.Quotient (K : Set G) (H : Set G) → Quotient columnRel :=
    Quotient.lift (fun g => Quotient.mk columnRel (M g)) (fun g g' h =>
      Quotient.sound ((sameColumns g g').mp (DoubleCoset.eq''.mpr h)))
  have bijective : Function.Bijective forget := by
    constructor
    · intro u v
      refine Quotient.inductionOn₂' u v (fun g g' h => ?_)
      exact (sameColumns g g').mpr (Quotient.exact h)
    · intro q
      refine Quotient.inductionOn q (fun mat => ?_)
      let g := (ordered.symm mat).out
      refine ⟨DoubleCoset.mk K H g, ?_⟩
      change Quotient.mk columnRel (M g) = Quotient.mk columnRel mat
      have hg : DoubleCoset.mk K P g = ordered.symm mat := DoubleCoset.out_eq' _
      rw [show M g = mat from (congrArg ordered hg).trans (ordered.apply_symm_apply mat)]
  -- The repeated-weight defect in Dörfler–Ikenmeyer–Panova (18 March 2020
  -- NSF PDF, Prop. 4.5 p. 10 and Prop. 4.8 p. 12) is downstream of this
  -- classification. The printed repeated-monomial term uses [a]_q.
  -- A repeated middle weight j contributes q^(2*j), giving [a]_(q^2).
  -- At a = b = 4 and shape (11, 3, 2), the orbit counts give
  -- 14 - 10 - 9 + 5 + 4 - 3 = 1. The printed formula gives 3.
  -- Article §2 uses the corrected pair count. This proof uses the orbits directly.
  exact ⟨hle, ordered, Equiv.ofBijective forget bijective, hordered, fun _ => rfl⟩)

#print axioms ParabolicIntersectionMatrices

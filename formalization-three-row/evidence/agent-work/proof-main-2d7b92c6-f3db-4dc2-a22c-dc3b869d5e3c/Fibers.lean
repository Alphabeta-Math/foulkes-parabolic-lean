import Parameters
import Riggings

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

#print axioms KohExpansionProof.rootIdentity

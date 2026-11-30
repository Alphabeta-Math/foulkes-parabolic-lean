import TauCeti.RepresentationTheory.Symmetric.FrobeniusCharacteristic
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Bialternant
import TauCeti.RepresentationTheory.Induction.Permutation
import TauCeti.RepresentationTheory.Induction.FiniteDimensional.Adjunction
import TauCeti.GroupTheory.Perm.WreathProduct.Basic
import FoulkesThreeRow.GaussianRectangleEnumeration

set_option maxHeartbeats 2000000

namespace FoulkesTwoRowChainProof

open scoped BigOperators

/- The opening paragraph of Corollary 6 (p. 4) constructs the two segments,
identifies the unique index, and enumerates the ranks. The three declarations
below adapt this project's checked docs/research/two-row-support/TwoRowSupport.lean
(SHA-256 e9f353278767f2f5470e99433814c22f72f606f54fcb6c27d225b95f6ad8eaa3).
The second segment uses Ioc so the shared corner occurs once. Subtracting 2*j
from the rank gives a bijection with the range of the q-integer. -/

private def rectangle (c : Nat) : Finset (Nat × Nat) :=
  ((Finset.Icc 0 c) ×ˢ (Finset.Icc 0 c)).filter (fun p => p.2 ≤ p.1)
private def chain (c j : Nat) : Finset (Nat × Nat) :=
  (Finset.Icc j (c-j)).image (fun x => (x,j)) ∪
    (Finset.Ioc j (c-j)).image (fun y => (c-j,y))

/-- A partition in a two-row rectangle belongs to the unique chain
j = min(second coordinate, c - first coordinate). -/
private theorem chain_partition (c : Nat) (p : Nat × Nat) (j : Nat) :
    (j ∈ Finset.range (c/2+1) ∧ p ∈ chain c j) ↔
      p ∈ rectangle c ∧ j = min p.2 (c-p.1) := by
  rcases p with ⟨x,y⟩
  simp only [chain, rectangle, Finset.mem_range, Finset.mem_union, Finset.mem_image,
    Finset.mem_Icc, Finset.mem_Ioc, Prod.mk.injEq, Finset.mem_filter, Finset.mem_product]
  constructor
  · rintro ⟨hj, (⟨z, hz, he⟩ | ⟨z, hz, he⟩)⟩
    · obtain ⟨rfl, rfl⟩ := he
      omega
    · obtain ⟨rfl, rfl⟩ := he
      omega
  · rintro ⟨h,jmin⟩
    constructor
    · omega
    · by_cases hxy : y ≤ c-x
      · left
        refine ⟨x, ?_, ?_⟩
        · omega
        · constructor <;> omega
      · right
        refine ⟨y, ?_, ?_⟩
        · omega
        · constructor <;> omega

/-- Every one of these chains is ordered coordinatewise. -/
private theorem chain_isChain (c j : Nat) :
    IsChain (fun p q : Nat × Nat => p.1 ≤ q.1 ∧ p.2 ≤ q.2)
      (↑(chain c j) : Set (Nat × Nat)) := by
  intro p hp q hq _
  simp only [chain, Finset.mem_coe, Finset.mem_union, Finset.mem_image,
    Finset.mem_Icc, Finset.mem_Ioc] at hp hq
  rcases hp with ⟨x,hx,rfl⟩ | ⟨y,hy,rfl⟩ <;>
    rcases hq with ⟨z,hz,rfl⟩ | ⟨w,hw,rfl⟩ <;>
      omega

/-- The rank polynomial of the jth chain in the two-row rectangle. -/
private theorem chain_sum (c j : Nat) (hj : 2*j ≤ c) :
    ∑ p ∈ chain c j, (Polynomial.X : Polynomial Rat)^(p.1+p.2) =
      (Polynomial.X : Polynomial Rat)^(2*j) *
        ∑ i ∈ Finset.range (2*c-4*j+1), (Polynomial.X : Polynomial Rat)^i := by
  rw [Finset.mul_sum]
  refine Finset.sum_bij (fun p _ => p.1+p.2-2*j) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [chain, Finset.mem_union, Finset.mem_image, Finset.mem_Icc, Finset.mem_Ioc] at hp
    rcases hp with ⟨x,hx,rfl⟩ | ⟨y,hy,rfl⟩ <;>
      apply Finset.mem_range.mpr <;> omega
  · intro p hp q hq he
    simp only [chain, Finset.mem_union, Finset.mem_image, Finset.mem_Icc, Finset.mem_Ioc] at hp hq
    rcases hp with ⟨x,hx,rfl⟩ | ⟨y,hy,rfl⟩ <;>
      rcases hq with ⟨z,hz,rfl⟩ | ⟨w,hw,rfl⟩ <;>
      apply Prod.ext <;> omega
  · intro i hi
    have hi' := Finset.mem_range.mp hi
    by_cases ht : 2*j+i ≤ c
    · refine ⟨(j+i,j), ?_, ?_⟩
      · apply Finset.mem_union_left
        exact Finset.mem_image.mpr ⟨j+i, Finset.mem_Icc.mpr ⟨by omega,by omega⟩,rfl⟩
      · dsimp only
        omega
    · refine ⟨(c-j,2*j+i-(c-j)), ?_, ?_⟩
      · apply Finset.mem_union_right
        exact Finset.mem_image.mpr ⟨2*j+i-(c-j), Finset.mem_Ioc.mpr ⟨by omega,by omega⟩,rfl⟩
      · dsimp only
        omega
  · intro p hp
    have hb : 2*j ≤ p.1+p.2 := by
      simp only [chain, Finset.mem_union, Finset.mem_image, Finset.mem_Icc, Finset.mem_Ioc] at hp
      rcases hp with ⟨x,hx,rfl⟩ | ⟨y,hy,rfl⟩ <;> omega
    rw [← pow_add]
    congr 1
    omega

private def twoParts (x y : Nat) : Multiset Nat :=
  x ::ₘ y ::ₘ 0

private theorem mem_twoParts (i x y : Nat) : i ∈ twoParts x y ↔ i = x ∨ i = y := by
  simp [twoParts]

private theorem sum_twoParts (x y : Nat) : (twoParts x y).sum = x + y := by
  simp [twoParts]

private theorem rectangle_mem {c : Nat} {p : Nat × Nat} :
    p ∈ rectangle c ↔ p.2 ≤ p.1 ∧ p.1 ≤ c := by
  simp only [rectangle, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Nat.zero_le,
    true_and]
  omega

/-- Order at most two positive parts and fill vacant positions with zeros. -/
private theorem sorted_pair {s : Multiset Nat} (hcard : s.card ≤ 2)
    (hpos : ∀ i ∈ s, 0 < i) :
    ∃ x y : Nat, y ≤ x ∧ (twoParts x y).filter (· ≠ 0) = s := by
  obtain ⟨parts, rfl⟩ := Quotient.exists_rep s
  change parts.length ≤ 2 at hcard
  change ∃ x y : Nat, y ≤ x ∧ (twoParts x y).filter (· ≠ 0) = (parts : Multiset Nat)
  rcases parts with _ | ⟨a, _ | ⟨b, _ | ⟨d, rest⟩⟩⟩
  · exact ⟨0, 0, le_rfl, by simp [twoParts]⟩
  · have ha : a ≠ 0 := (hpos a (by simp)).ne'
    refine ⟨a, 0, Nat.zero_le a, ?_⟩
    simp only [twoParts, Multiset.filter_cons_of_pos (p := (· ≠ 0)) _ ha,
      Multiset.filter_cons_of_neg (p := (· ≠ 0)) _ (not_not_intro rfl), Multiset.filter_zero]
    rfl
  · have ha : a ≠ 0 := (hpos a (by simp)).ne'
    have hb : b ≠ 0 := (hpos b (by simp)).ne'
    obtain hab | hba := le_total a b
    · refine ⟨b, a, hab, ?_⟩
      rw [twoParts, Multiset.cons_swap b a]
      simp only [Multiset.filter_cons_of_pos (p := (· ≠ 0)) _ ha,
        Multiset.filter_cons_of_pos (p := (· ≠ 0)) _ hb, Multiset.filter_zero]
      rfl
    · refine ⟨a, b, hba, ?_⟩
      simp only [twoParts, Multiset.filter_cons_of_pos (p := (· ≠ 0)) _ ha,
        Multiset.filter_cons_of_pos (p := (· ≠ 0)) _ hb, Multiset.filter_zero]
      rfl
  · simp at hcard

-- Corollary 6, concluding Gaussian identity: make the article's use of the
-- rectangle interpretation from §1 explicit at each coefficient. Mathlib stores
-- only positive parts, so the bijection drops zero entries and pads on the right.
-- In Dörfler–Ikenmeyer–Panova's 2020 preprint, p. 10, Prop. 4.5,
-- the printed repeated-coordinate term uses q^j for a repeat of j.
-- The multiset below keeps both occurrences, giving (j,j) rank j+j.
-- https://par.nsf.gov/servlets/purl/10173796
private theorem rank_fibre_card (c n : Nat) :
    ((rectangle c).filter (fun p => p.1 + p.2 = n)).card =
      ((Nat.Partition.restricted n (fun i => i ≤ c)).filter
        (fun p => p.parts.card ≤ 2)).card := by
  let fibre := (rectangle c).filter (fun p => p.1 + p.2 = n)
  let restricted := (Nat.Partition.restricted n (fun i => i ≤ c)).filter
    (fun p => p.parts.card ≤ 2)
  have rank {p : Nat × Nat} (hp : p ∈ fibre) : p.1 + p.2 = n :=
    (Finset.mem_filter.mp hp).2
  have bounds {p : Nat × Nat} (hp : p ∈ fibre) : p.2 ≤ p.1 ∧ p.1 ≤ c :=
    rectangle_mem.mp (Finset.mem_filter.mp hp).1
  let partition (p : Nat × Nat) (hp : p ∈ fibre) : Nat.Partition n :=
    Nat.Partition.ofSums n (twoParts p.1 p.2) ((sum_twoParts _ _).trans (rank hp))
  change fibre.card = restricted.card
  refine Finset.card_bij partition ?_ ?_ ?_
  · intro p hp
    apply Finset.mem_filter.mpr
    constructor
    · apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      intro i hi
      change i ∈ (twoParts p.1 p.2).filter (· ≠ 0) at hi
      have hm := (Multiset.mem_filter.mp hi).1
      rcases (mem_twoParts i p.1 p.2).mp hm with rfl | rfl
      · exact (bounds hp).2
      · exact (bounds hp).1.trans (bounds hp).2
    · change ((twoParts p.1 p.2).filter (· ≠ 0)).card ≤ 2
      exact (Multiset.card_le_card (Multiset.filter_le _ _)).trans (by simp [twoParts])
  · intro p hp r hr h
    have he : (twoParts p.1 p.2).filter (· ≠ 0) =
        (twoParts r.1 r.2).filter (· ≠ 0) :=
      congrArg Nat.Partition.parts h
    -- Every nonzero first entry is present in the common multiset. Being the
    -- larger entry, it is bounded by the other pair's first entry, in both directions.
    have le_first {x y u v : Nat} (hv : v ≤ u)
        (hs : (twoParts x y).filter (· ≠ 0) = (twoParts u v).filter (· ≠ 0)) :
        x ≤ u := by
      by_cases hx : x = 0
      · simp [hx]
      · have hm : x ∈ (twoParts x y).filter (· ≠ 0) :=
          Multiset.mem_filter.mpr ⟨(mem_twoParts x x y).mpr (Or.inl rfl), hx⟩
        rw [hs] at hm
        rcases (mem_twoParts x u v).mp (Multiset.mem_filter.mp hm).1 with rfl | rfl
        · exact le_rfl
        · exact hv
    have hfirst := (le_first (bounds hr).1 he).antisymm (le_first (bounds hp).1 he.symm)
    have hpRank := rank hp
    have hrRank := rank hr
    exact Prod.ext hfirst (by omega)
  · intro p hp
    obtain ⟨hpRestricted, hpCard⟩ := Finset.mem_filter.mp hp
    have hcap : ∀ i ∈ p.parts, i ≤ c := (Finset.mem_filter.mp hpRestricted).2
    obtain ⟨x, y, hyx, hparts⟩ := sorted_pair hpCard (fun _ hi => p.parts_pos hi)
    have hxc : x ≤ c := by
      by_cases hx : x = 0
      · simp [hx]
      · apply hcap
        rw [← hparts]
        exact Multiset.mem_filter.mpr ⟨(mem_twoParts x x y).mpr (Or.inl rfl), hx⟩
    have sum_filtered := (Nat.Partition.ofMultiset (twoParts x y)).parts_sum
    change ((twoParts x y).filter (· ≠ 0)).sum = (twoParts x y).sum at sum_filtered
    have hsum : x + y = n := by
      rw [← sum_twoParts, ← sum_filtered, hparts, p.parts_sum]
    refine ⟨(x, y), Finset.mem_filter.mpr ⟨rectangle_mem.mpr ⟨hyx, hxc⟩, hsum⟩, ?_⟩
    exact Nat.Partition.ext hparts

private theorem rectangle_sum_coeff (c n : Nat) :
    (∑ p ∈ rectangle c, (Polynomial.X : Polynomial Rat) ^ (p.1 + p.2)).coeff n =
      (((Nat.Partition.restricted n (fun i => i ≤ c)).filter
        (fun p => p.parts.card ≤ 2)).card : Rat) := by
  rw [Polynomial.finsetSum_coeff, ← rank_fibre_card]
  simp only [Polynomial.coeff_X_pow]
  rw [← Finset.sum_boole (fun p : Nat × Nat => p.1 + p.2 = n) (rectangle c)]
  apply Finset.sum_congr rfl
  intro p _
  by_cases h : p.1 + p.2 = n
  · rw [ite_eq_left h, ite_eq_left h.symm]
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]

private theorem rectangle_sum_chains (c : Nat) :
    ∑ p ∈ rectangle c, (Polynomial.X : Polynomial Rat) ^ (p.1 + p.2) =
      ∑ j ∈ Finset.range (c / 2 + 1),
        ∑ p ∈ chain c j, (Polynomial.X : Polynomial Rat) ^ (p.1 + p.2) := by
  let index (p : Nat × Nat) := min p.2 (c - p.1)
  let indices := Finset.range (c / 2 + 1)
  have maps_to (p : Nat × Nat) (hp : p ∈ rectangle c) : index p ∈ indices :=
    ((chain_partition c p (index p)).mpr ⟨hp, rfl⟩).1
  refine (Finset.sum_fiberwise_of_maps_to maps_to _).symm.trans (Finset.sum_congr rfl ?_)
  intro j hj
  have fibre : (rectangle c).filter (fun p => index p = j) = chain c j := by
    ext p
    rw [Finset.mem_filter]
    exact ⟨fun ⟨hp, h⟩ => ((chain_partition c p j).mpr ⟨hp, h.symm⟩).2,
      fun hp => let h := (chain_partition c p j).mp ⟨hj, hp⟩; ⟨h.1, h.2.symm⟩⟩
  rw [fibre]

end FoulkesTwoRowChainProof

theorem TwoRowRectangleChainDecomposition : (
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
let q : Polynomial Rat := Polynomial.X
∀ c : Nat,
  let rectangle : Finset (Nat × Nat) :=
    Finset.filter (fun p : Nat × Nat => p.2 ≤ p.1)
      (Finset.product (Finset.Icc 0 c) (Finset.Icc 0 c))
  let indices := Finset.range (c / 2 + 1)
  let chain : Nat → Finset (Nat × Nat) := fun j =>
    Finset.image (fun x => (x, j)) (Finset.Icc j (c - j)) ∪
      Finset.image (fun y => (c - j, y)) (Finset.Ioc j (c - j))
  (∀ (p : Nat × Nat) (j : Nat),
    (j ∈ indices ∧ p ∈ chain j) ↔
      p ∈ rectangle ∧ j = Min.min p.2 (c - p.1)) ∧
  (∀ j ∈ indices,
    IsChain (fun p r : Nat × Nat => p.1 ≤ r.1 ∧ p.2 ≤ r.2) (↑(chain j) : Set (Nat × Nat)) ∧
      Finset.sum (chain j) (fun p => q ^ (p.1 + p.2)) =
        q ^ (2 * j) * qInteger (2 * c - 4 * j + 1)) ∧
  gaussian (c + 2) 2 =
    Finset.sum indices (fun j => q ^ (2 * j) * qInteger (2 * c - 4 * j + 1))
) :=
(by
  -- Corollary 6, p. 4, first paragraph. Use the reviewed rectangle, range,
  -- and two chain segments with the checked membership and rank proofs.
  dsimp only
  intro c
  refine ⟨FoulkesTwoRowChainProof.chain_partition c, ?_, ?_⟩
  · intro j hj
    have hjBound := Finset.mem_range.mp hj
    exact ⟨FoulkesTwoRowChainProof.chain_isChain c j,
      FoulkesTwoRowChainProof.chain_sum c j (by omega)⟩
  · -- Corollary 6's last equality uses §1's rectangle enumeration. Connect
    -- the recurrence to the sum over pairs coefficientwise via the registered
    -- GaussianRectangleEnumeration.2 at height 2, then reindex by the unique chain.
    -- Registered supplier source SHA-256
    -- 51a28d87196fcefb04d6725c5a0978f0be9aa1db9420f6a9324561ef0bd7cd5c.
    let rectangle := FoulkesTwoRowChainProof.rectangle c
    let indices := Finset.range (c / 2 + 1)
    let monomial (p : Nat × Nat) := (Polynomial.X : Polynomial Rat) ^ (p.1 + p.2)
    trans Finset.sum rectangle monomial
    · apply AddMonoidAlgebra.ext
      apply DFunLike.ext
      intro n
      exact (GaussianRectangleEnumeration.2 2 c n).trans
        (FoulkesTwoRowChainProof.rectangle_sum_coeff c n).symm
    · refine (FoulkesTwoRowChainProof.rectangle_sum_chains c).trans ?_
      change Finset.sum indices (fun j => Finset.sum (FoulkesTwoRowChainProof.chain c j) monomial) = _
      refine Finset.sum_congr rfl ?_
      intro j hj
      have hjBound := Finset.mem_range.mp hj
      exact FoulkesTwoRowChainProof.chain_sum c j (by omega))

#print axioms GaussianRectangleEnumeration
#print axioms TwoRowRectangleChainDecomposition

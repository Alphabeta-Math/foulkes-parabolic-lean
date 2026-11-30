import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.RingTheory.Localization.FractionRing
import FoulkesThreeRow.GaussianRectangleEnumeration
import FoulkesThreeRow.QIntegerProductDecomposition

namespace FoulkesTwoRowSupport

def rectangle (c : Nat) : Finset (Nat × Nat) :=
  ((Finset.Icc 0 c) ×ˢ (Finset.Icc 0 c)).filter (fun p => p.2 ≤ p.1)
def chain (c j : Nat) : Finset (Nat × Nat) :=
  (Finset.Icc j (c-j)).image (fun x => (x,j)) ∪
    (Finset.Ioc j (c-j)).image (fun y => (c-j,y))

/-- A partition in a two-row rectangle belongs to the unique chain
j = min(second coordinate, c - first coordinate). -/
theorem chain_partition (c : Nat) (p : Nat × Nat) (j : Nat) :
    (j ∈ Finset.range (c/2+1) ∧ p ∈ chain c j) ↔
      p ∈ rectangle c ∧ j = min p.2 (c-p.1) := by
  rcases p with ⟨x,y⟩
  simp only [chain, rectangle, Finset.mem_range, Finset.mem_union, Finset.mem_image,
    Finset.mem_Icc, Finset.mem_Ioc, Prod.mk.injEq, Finset.mem_filter, Finset.mem_product]
  constructor
  · rintro ⟨hj, (⟨z, hz, he⟩ | ⟨z, hz, he⟩)⟩
    · obtain ⟨rfl,rfl⟩ := he
      omega
    · obtain ⟨rfl,rfl⟩ := he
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
theorem chain_isChain (c j : Nat) :
    IsChain (fun p q : Nat × Nat => p.1 ≤ q.1 ∧ p.2 ≤ q.2)
      (↑(chain c j) : Set (Nat × Nat)) := by
  intro p hp q hq _
  simp only [chain, Finset.mem_coe, Finset.mem_union, Finset.mem_image,
    Finset.mem_Icc, Finset.mem_Ioc] at hp hq
  rcases hp with ⟨x,hx,rfl⟩ | ⟨y,hy,rfl⟩ <;>
    rcases hq with ⟨z,hz,rfl⟩ | ⟨w,hw,rfl⟩ <;>
      omega

/-- The rank polynomial of the jth chain in the two-row rectangle. -/
theorem chain_sum (c j : Nat) (hj : 2*j ≤ c) :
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
      apply Prod.ext <;> simp_all only [Prod.fst,Prod.snd] <;> omega
  · intro i hi
    have hi' := Finset.mem_range.mp hi
    by_cases ht : 2*j+i ≤ c
    · refine ⟨(j+i,j), ?_, ?_⟩
      · apply Finset.mem_union_left
        exact Finset.mem_image.mpr ⟨j+i, Finset.mem_Icc.mpr ⟨by omega,by omega⟩,rfl⟩
      · simp only [Prod.fst,Prod.snd]; omega
    · refine ⟨(c-j,2*j+i-(c-j)), ?_, ?_⟩
      · apply Finset.mem_union_right
        exact Finset.mem_image.mpr ⟨2*j+i-(c-j), Finset.mem_Ioc.mpr ⟨by omega,by omega⟩,rfl⟩
      · simp only [Prod.fst,Prod.snd]; omega
  · intro p hp
    have hb : 2*j ≤ p.1+p.2 := by
      simp only [chain, Finset.mem_union, Finset.mem_image, Finset.mem_Icc, Finset.mem_Ioc] at hp
      rcases hp with ⟨x,hx,rfl⟩ | ⟨y,hy,rfl⟩ <;> omega
    rw [← pow_add]
    congr 1
    omega

end FoulkesTwoRowSupport
#print axioms FoulkesTwoRowSupport.chain_partition
#print axioms FoulkesTwoRowSupport.chain_isChain

#print axioms FoulkesTwoRowSupport.chain_sum

#check GaussianRectangleEnumeration
#check QIntegerProductDecomposition
#check Nat.Partition.ofSums
#check Nat.Partition.count_ofSums_of_ne_zero
#check Finset.card_bij
#check Finset.sum_fiberwise_of_maps_to
#check Finset.sum_boole
#check Finset.prod_range_add
#check Polynomial.finsetSum_coeff
#check Polynomial.coeff_X_pow_mul'
#check Polynomial.coeff_map
#check IsFractionRing.injective
#check geom_sum_mul_neg

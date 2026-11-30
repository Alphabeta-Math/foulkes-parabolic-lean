import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic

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

lemma rectangle_succ (c : Nat) :
    rectangle (c+1) = (Finset.Icc 0 (c+1)).image (fun x => (x,0)) ∪
      (rectangle c).image (fun p => (p.1+1,p.2+1)) := by
  ext p
  rcases p with ⟨x,y⟩
  simp only [rectangle, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
    Finset.mem_union, Finset.mem_image, Prod.mk.injEq]
  constructor
  · intro h
    by_cases hy : y=0
    · left; exact ⟨x,by omega, rfl, hy.symm⟩
    · right; exact ⟨(x-1,y-1), by simp only [Prod.fst,Prod.snd]; omega,
        by omega, by omega⟩
  · rintro (⟨z,hz,rfl,rfl⟩ | ⟨⟨u,v⟩,h,he⟩)
    · omega
    · simp only [Prod.fst,Prod.snd] at h he
      omega

lemma rectangle_rank_sum_succ (c : Nat) :
    ∑ p ∈ rectangle (c+1), (Polynomial.X : Polynomial Rat)^(p.1+p.2) =
      (∑ x ∈ Finset.range (c+2), (Polynomial.X : Polynomial Rat)^x) +
        Polynomial.X^2 * ∑ p ∈ rectangle c, (Polynomial.X : Polynomial Rat)^(p.1+p.2) := by
  have hd : Disjoint ((Finset.Icc 0 (c+1)).image (fun x => (x,0)))
      ((rectangle c).image (fun p => (p.1+1,p.2+1))) := by
    apply Finset.disjoint_left.mpr
    intro p hp hq
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨⟨u,v⟩,hq,he⟩ := Finset.mem_image.mp hq
    have := congrArg Prod.snd he
    simp only [Prod.snd] at this
    omega
  rw [rectangle_succ, Finset.sum_union hd]
  rw [Finset.sum_image (fun x _ y _ h => congrArg Prod.fst h)]
  have hinj : Function.Injective (fun p : Nat × Nat => (p.1+1,p.2+1)) := by
    intro p q h
    rcases p with ⟨x,y⟩; rcases q with ⟨z,w⟩
    simp only [Prod.mk.injEq] at h ⊢
    omega
  rw [Finset.sum_image (fun x _ y _ h => hinj h)]
  simp only [Nat.add_zero]
  rw [← Nat.range_succ_eq_Icc_zero (c+1), Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro p hp
  rw [show p.1+1+(p.2+1) = 2+(p.1+p.2) by omega, pow_add]

noncomputable def gaussianInt : Nat → Nat → Polynomial Int :=
  Nat.rec (motive := fun _ => Nat → Polynomial Int)
    (fun | 0 => 1 | _+1 => 0)
    (fun _ previous => fun | 0 => 1 | k+1 => previous k + Polynomial.X^(k+1)*previous (k+1))
noncomputable def gaussian (u v : Nat) : Polynomial Rat :=
  Polynomial.map (Int.castRingHom Rat) (gaussianInt u v)

lemma gaussian_zero (n : Nat) : gaussian n 0 = 1 := by
  cases n <;> simp [gaussian,gaussianInt]
lemma gaussian_succ (n k : Nat) : gaussian (n+1) (k+1) =
    gaussian n k + Polynomial.X^(k+1)*gaussian n (k+1) := by
  simp [gaussian,gaussianInt]
lemma gaussian_one (n : Nat) : gaussian n 1 =
    ∑ i ∈ Finset.range n, (Polynomial.X : Polynomial Rat)^i := by
  induction n with
  | zero => simp [gaussian,gaussianInt]
  | succ n ih =>
    rw [gaussian_succ n 0,gaussian_zero,pow_one,ih,geom_sum_succ]
    ring

/-- The literal q-Pascal Gaussian enumerates two-row rectangle pairs by rank. -/
theorem gaussian_rectangle (c : Nat) : gaussian (c+2) 2 =
    ∑ p ∈ rectangle c, (Polynomial.X : Polynomial Rat)^(p.1+p.2) := by
  induction c with
  | zero =>
    norm_num [gaussian,gaussianInt,rectangle]
    simp only [Finset.sum_filter, Finset.sum_singleton]
    norm_num
  | succ c ih =>
    rw [show c+1+2=(c+2)+1 by omega,gaussian_succ (c+2) 1,
      gaussian_one, ih, rectangle_rank_sum_succ]

/-- Splitting the rectangle into its chains gives the two-row Gaussian sum. -/
theorem gaussian_chain_sum (c : Nat) : gaussian (c+2) 2 =
    ∑ j ∈ Finset.range (c/2+1), (Polynomial.X : Polynomial Rat)^(2*j) *
      ∑ i ∈ Finset.range (2*c-4*j+1), (Polynomial.X : Polynomial Rat)^i := by
  have hmaps : ∀ p ∈ rectangle c, min p.2 (c-p.1) ∈ Finset.range (c/2+1) := by
    intro p hp
    exact ((chain_partition c p (min p.2 (c-p.1))).mpr ⟨hp,rfl⟩).1
  have hfiber (j : Nat) (hj : j ∈ Finset.range (c/2+1)) :
      (rectangle c).filter (fun p => min p.2 (c-p.1)=j) = chain c j := by
    ext p
    rw [Finset.mem_filter]
    constructor
    · rintro ⟨hp,he⟩
      exact ((chain_partition c p j).mpr ⟨hp,he.symm⟩).2
    · intro hp
      obtain ⟨hr,he⟩ := (chain_partition c p j).mp ⟨hj,hp⟩
      exact ⟨hr,he.symm⟩
  rw [gaussian_rectangle c]
  calc
    _ = ∑ j ∈ Finset.range (c/2+1),
        ∑ p ∈ (rectangle c).filter (fun p => min p.2 (c-p.1)=j),
          (Polynomial.X : Polynomial Rat)^(p.1+p.2) :=
      (Finset.sum_fiberwise_of_maps_to hmaps _).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [hfiber j hj]
      apply chain_sum
      have := Finset.mem_range.mp hj
      omega

end FoulkesTwoRowSupport



 theorem FullTwoRowEndpoint : (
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
) := by
  intro qInteger gaussianInt gaussian q c rectangle indices chain
  refine ⟨?_, ?_, ?_⟩
  · intro p j
    exact FoulkesTwoRowSupport.chain_partition c p j
  · intro j hj
    refine ⟨FoulkesTwoRowSupport.chain_isChain c j, ?_⟩
    apply FoulkesTwoRowSupport.chain_sum
    have := Finset.mem_range.mp hj
    omega
  · exact FoulkesTwoRowSupport.gaussian_chain_sum c

#print axioms FullTwoRowEndpoint

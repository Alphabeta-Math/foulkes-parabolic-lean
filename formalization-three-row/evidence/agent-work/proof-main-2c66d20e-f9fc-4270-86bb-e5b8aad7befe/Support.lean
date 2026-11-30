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

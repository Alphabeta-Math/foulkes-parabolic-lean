namespace FoulkesRepeatedThirdWeightProof

open Polynomial

noncomputable section

private abbrev q : Polynomial ℚ := X

private def gaussianInt : ℕ → ℕ → Polynomial ℤ :=
  Nat.rec (motive := fun _ => Nat → Polynomial ℤ)
    (fun | 0 => 1 | _ + 1 => 0)
    (fun _ previous => fun
      | 0 => 1
      | k + 1 => previous k + (X : Polynomial ℤ) ^ (k + 1) * previous (k + 1))

private def gaussian (u v : ℕ) : Polynomial ℚ := map (Int.castRingHom ℚ) (gaussianInt u v)

private def weakPairs (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun p => p.1 ≤ p.2)

private def pairTerm {n : ℕ} (p : Fin n × Fin n) : Polynomial ℚ :=
  q ^ (p.1.val + p.2.val)

private def weakSum (n : ℕ) : Polynomial ℚ := ∑ p ∈ weakPairs n, pairTerm p

-- §2, Lemma 2, third-weight-two step. Split the weak pairs on equality.
-- The diagonal term has degree j+j. In the strict part use the inverse
-- direction of (j,k) ↦ (j,k−1) to express the sum as X times a weak sum.
private theorem weak_split (n : ℕ) :
    weakSum (n + 1) =
      (∑ j ∈ Finset.range (n + 1), q ^ (j + j)) + q * weakSum n := by
  unfold weakSum
  rw [← Finset.sum_filter_add_sum_filter_not (weakPairs (n + 1))
    (fun p : Fin (n + 1) × Fin (n + 1) => p.1 = p.2) pairTerm]
  congr 1
  · symm
    refine Finset.sum_bij (fun j hj =>
      let i : Fin (n + 1) := ⟨j, Finset.mem_range.mp hj⟩
      (i, i)) ?_ ?_ ?_ ?_
    · intro j hj
      simp [weakPairs]
    · intro i hi j hj h
      exact congrArg (fun p : Fin (n + 1) × Fin (n + 1) => p.1.val) h
    · intro p hp
      have he : p.1 = p.2 := (Finset.mem_filter.mp hp).2
      refine ⟨p.1.val, Finset.mem_range.mpr p.1.isLt, ?_⟩
      exact Prod.ext rfl he
    · intros
      rfl
  · rw [Finset.mul_sum]
    symm
    refine Finset.sum_bij (fun p _ => (p.1.castSucc, p.2.succ)) ?_ ?_ ?_ ?_
    · intro p hp
      have h : p.1.val ≤ p.2.val := (Finset.mem_filter.mp hp).2
      simp only [weakPairs, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, ?_⟩
      · change p.1.val ≤ p.2.val + 1
        omega
      · intro he
        have hv : p.1.val = p.2.val + 1 := congrArg Fin.val he
        omega
    · intro p _ t _ h
      have h₁ : p.1.val = t.1.val :=
        congrArg (fun z : Fin (n + 1) × Fin (n + 1) => z.1.val) h
      have h₂ : p.2.val + 1 = t.2.val + 1 :=
        congrArg (fun z : Fin (n + 1) × Fin (n + 1) => z.2.val) h
      exact Prod.ext (Fin.ext h₁) (Fin.ext (Nat.add_right_cancel h₂))
    · intro p hp
      have hle : p.1.val ≤ p.2.val := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
      have hne : p.1.val ≠ p.2.val := fun h =>
        (Finset.mem_filter.mp hp).2 (Fin.ext h)
      have h₂ := p.2.isLt
      refine ⟨(⟨p.1.val, by omega⟩, ⟨p.2.val - 1, by omega⟩), ?_, ?_⟩
      · simp only [weakPairs, Finset.mem_filter, Finset.mem_univ, true_and]
        change p.1.val ≤ p.2.val - 1
        omega
      · refine Prod.ext (Fin.ext rfl) ?_
        apply Fin.ext
        change p.2.val - 1 + 1 = p.2.val
        omega
    · intro p _
      change q * q ^ (p.1.val + p.2.val) = q ^ (p.1.val + (p.2.val + 1))
      rw [← Nat.add_assoc, pow_succ', mul_comm q]

-- The registered weak-pair theorem has a ≥ 4. The smaller rectangle for
-- a = 4 has width two, so its six terms are checked directly.
private theorem weak_three : weakSum 3 = gaussian 4 2 := by
  classical
  have step (n k : ℕ) :
      gaussianInt (n + 1) (k + 1) =
        gaussianInt n k + (X : Polynomial ℤ) ^ (k + 1) * gaussianInt n (k + 1) := rfl
  have bottom (n : ℕ) : gaussianInt n 0 = 1 := by cases n <;> rfl
  have zero (k : ℕ) : gaussianInt 0 (k + 1) = 0 := rfl
  unfold weakSum weakPairs pairTerm gaussian
  rw [Finset.sum_filter, ← Finset.univ_product_univ, Finset.sum_product]
  simp [Fin.sum_univ_succ, step, bottom, zero]
  ring

private theorem weak_gaussian (a : ℕ) (ha : 4 ≤ a) :
    weakSum a = gaussian (a + 1) 2 := by
  exact (UnorderedCoordinatePairGeneratingFunction a 4 ha (by decide)).2.2.2.1

private theorem gaussian_split (a : ℕ) (ha : 4 ≤ a) :
    gaussian (a + 1) 2 =
      (∑ j ∈ Finset.range a, q ^ (j + j)) + q * gaussian a 2 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show a ≠ 0 by omega)
  have hn : weakSum n = gaussian (n + 1) 2 := by
    by_cases h : 4 ≤ n
    · exact weak_gaussian n h
    · have h3 : n = 3 := by omega
      subst n
      exact weak_three
  rw [← weak_gaussian (n + 1) ha, weak_split, hn]

end

end FoulkesRepeatedThirdWeightProof

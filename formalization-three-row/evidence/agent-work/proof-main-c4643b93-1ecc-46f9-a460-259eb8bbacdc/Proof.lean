by
  intro _ _ _ _ _ _ _ _ a b r ha hb hr hab first second hf hs
  let labels := orderedLabels first ++ orderedLabels second
  let D : Int := Int.ofNat (a * b) - 6
  let t : Int := Int.ofNat r - 2
  change ∃ shift : Nat, 2 * Int.ofNat shift + Int.ofNat labels.sum = D ∧
    ∃ markings : Finset (List Int),
      (∀ marks, marks ∈ markings ↔ admissible labels marks D t) ∧
      (let degree := t - Int.ofNat shift
       if degree < 0 then 0
       else AddMonoidAlgebra.coeff ((1 - Polynomial.X) *
         (labels.map (fun d => qInteger (d + 1))).prod) degree.toNat) = (markings.card : Rat)
  -- Theorem 5, first step: the two KOH shifts from Proposition 3.4 add.
  obtain ⟨shift, hshift⟩ := pair_shift ha hb hf hs
  have hnonempty : labels ≠ [] := by
    intro h
    exact orderedLabels_nonempty first (List.append_eq_nil_iff.mp h).1
  -- Theorem 5, coefficient step: use Lemma 4.2 on the concatenated list.
  -- The signed degree is kept until the negative case has been discharged.
  have hhalf : 2 * (t - Int.ofNat shift) ≤ (labels.sum : Int) := by
    have hbound : 2 * (r : Int) + 2 ≤ ((a * b : Nat) : Int) := by exact_mod_cast hab
    change 2 * (shift : Int) + (labels.sum : Int) = ((a * b : Nat) : Int) - 6 at hshift
    change 2 * ((r : Int) - 2 - (shift : Int)) ≤ (labels.sum : Int)
    omega
  obtain ⟨counted, hcounted, hcoeff⟩ :=
    signed_difference labels (t - Int.ofNat shift) hnonempty hhalf
  -- Compare the local enumeration with the registered finite pair fibre.
  obtain ⟨markings, hmarkings⟩ := finite_fiber ha hb hr hab hf hs
  refine ⟨shift, hshift, markings, hmarkings, ?_⟩
  have heq : counted = markings := by
    ext marks
    exact (hcounted marks).trans
      ((admissible_iff hshift).symm.trans (hmarkings marks).symm)
  rwa [heq] at hcoeff

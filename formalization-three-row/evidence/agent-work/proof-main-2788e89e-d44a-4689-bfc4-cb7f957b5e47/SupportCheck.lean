import Mathlib.Data.Finset.Sort
import FoulkesThreeRow.ThirdWeightPolynomials
import FoulkesThreeRow.MackeyDoubleCosetMultiplicity
import FoulkesThreeRow.ParabolicIntersectionMatrices
namespace FoulkesUnorderedTripleWeightsSupport

open Finset
open scoped BigOperators

private theorem coefficient_pairing {n : Nat} (F : FDRep Complex (Equiv.Perm (Fin n)))
    (colour : Fin n → Fin 3) (d : Fin 3 →₀ Nat)
    (hd : ∀ i, (univ.filter (fun x => colour x = i)).card = d i) :
    AddMonoidAlgebra.coeff
      (∑ shape : Nat.Partition n,
        TauCeti.ClassFunction.characterPairing
          (TauCeti.ClassFunction.ofFDRep (TauCeti.spechtModuleℂ shape))
          (TauCeti.ClassFunction.ofFDRep F) • TauCeti.schurPoly (Fin 3) Complex shape) d =
    TauCeti.ClassFunction.characterPairing
      (TauCeti.ClassFunction.ofFDRep
        (FDRep.of (Representation.ofMulAction Complex (Equiv.Perm (Fin n))
          (Equiv.Perm (Fin n) ⧸ TauCeti.fiberSubgroup colour))))
      (TauCeti.ClassFunction.ofFDRep F) := by
  classical
  let G := Equiv.Perm (Fin n)
  let X := G ⧸ TauCeti.fiberSubgroup colour
  let P := FDRep.of (Representation.ofMulAction Complex G X)
  change _ = TauCeti.ClassFunction.characterPairing _ _
  -- The all-alphabet cycle formula applies even when n exceeds three.
  rw [Finset.sum_congr rfl (fun shape _ => by
    rw [TauCeti.ClassFunction.ofFDRep_eq_ofCharacter (TauCeti.spechtModuleℂ shape)]),
    TauCeti.sum_characterPairing_smul_schurPoly,
    MvPolynomial.coeff_smul, MvPolynomial.coeff_sum,
    TauCeti.ClassFunction.characterPairing_symm,
    TauCeti.ClassFunction.characterPairing_ofFDRep]
  have hcard : Nat.card G = n.factorial := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
  rw [hcard, smul_eq_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro g _
  rw [MvPolynomial.coeff_smul, smul_eq_mul, TauCeti.ClassFunction.ofFDRep_apply,
    TauCeti.coeff_psumPart_partition]
  congr 1
  change _ = P.character g⁻¹
  rw [show P = FDRep.of (Representation.ofMulAction Complex G X) from rfl,
    FDRep.character_of, TauCeti.char_ofMulAction]
  change _ = (Nat.card (MulAction.fixedBy X g⁻¹) : Complex)
  rw [MulAction.fixedBy_inv, TauCeti.card_fixedPoints_quotient_fiberSubgroup, ← hd]
  rfl

private abbrev Triple (a : Nat) :=
  { t : Fin 3 → Fin (a + 1) // ∑ i, (t i).val = a }

private def coordinateSum {a b : Nat} (i : Fin 3) (m : Sym (Triple a) b) : Int :=
  (m.toMultiset.map (fun t => Int.ofNat (t.val i).val)).sum

private def columns {a b : Nat} (f : Fin b → Triple a) : Sym (Triple a) b :=
  ⟨univ.val.map f, by simp⟩

private theorem columns_sum {a b : Nat} (f : Fin b → Triple a) (i : Fin 3) :
    coordinateSum i (columns f) = ∑ j, Int.ofNat ((f j).val i).val := by
  unfold coordinateSum columns
  change Multiset.sum (Multiset.map _ (Multiset.map f univ.val)) = _
  rw [Multiset.map_map]
  rfl

private theorem columns_surjective (a b : Nat) :
    Function.Surjective (@columns a b) := by
  intro m
  obtain ⟨l, hl⟩ := Quotient.exists_rep m.toMultiset
  change (l : Multiset (Triple a)) = m.toMultiset at hl
  have hn : l.length = b := (congrArg Multiset.card hl).trans m.card_coe
  let f : Fin b → Triple a := fun i => l.get (Fin.cast hn.symm i)
  refine ⟨f, Subtype.ext ?_⟩
  change univ.val.map f = m.toMultiset
  rw [← hl]
  have huniv : ((List.finRange b : List (Fin b)) : Multiset (Fin b)) =
      (univ : Finset (Fin b)).val := by
    rw [← Finset.sort_univ, Finset.sort_eq]
  rw [← huniv, Multiset.map_coe, ← List.ofFn_eq_map]
  congr 1
  subst b
  exact List.ofFn_get l

private theorem columns_eq_iff {a b : Nat} (f g : Fin b → Triple a) :
    columns f = columns g ↔ ∃ τ : Equiv.Perm (Fin b), ∀ j, f (τ j) = g j := by
  classical
  have counts (t : Triple a) (v : Fin b → Triple a) :
      (columns v).toMultiset.count t = (univ.filter (fun j => v j = t)).card := by
    change (univ.val.map v).count t = _
    rw [Multiset.count_map, Finset.card_def, Finset.filter_val]
    simp only [eq_comm]
  constructor
  · intro h
    have hcard (t : Triple a) :
        Fintype.card {j // g j = t} = Fintype.card {j // f j = t} := by
      rw [Fintype.card_subtype, Fintype.card_subtype, ← counts, ← counts, h]
    let e (t : Triple a) := Fintype.equivOfCardEq (hcard t)
    exact ⟨Equiv.ofFiberEquiv e, Equiv.ofFiberEquiv_map e⟩
  · rintro ⟨τ, hτ⟩
    apply Subtype.ext
    apply Multiset.ext.mpr
    intro t
    change (columns f).toMultiset.count t = (columns g).toMultiset.count t
    rw [counts, counts, ← TauCeti.card_filter_comp_perm f τ t]
    simp only [hτ]

private theorem total_coordinateSum {a b : Nat} (m : Sym (Triple a) b) :
    ∑ i, coordinateSum i m = Int.ofNat (a * b) := by
  obtain ⟨f, rfl⟩ := columns_surjective a b m
  have hcol (j : Fin b) : ∑ i : Fin 3, Int.ofNat ((f j).val i).val = Int.ofNat a := by
    exact (Nat.cast_sum (R := Int) _ _).symm.trans (congrArg Int.ofNat (f j).property)
  simp only [columns_sum]
  rw [Finset.sum_comm]
  simp only [hcol, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_comm _ _

private theorem coordinateSum_nonneg {a b : Nat} (m : Sym (Triple a) b) (i : Fin 3) :
    0 ≤ coordinateSum i m := by
  obtain ⟨f, rfl⟩ := columns_surjective a b m
  rw [columns_sum]
  exact Finset.sum_nonneg (fun _ _ => Int.natCast_nonneg _)

private abbrev Matrix (a b : Nat) (rows : Fin 3 → Nat) :=
  { M : Fin 3 → Fin b → Nat //
    (∀ i, ∑ j, M i j = rows i) ∧ (∀ j, ∑ i, M i j = a) }

private def matrixColumn {a b : Nat} {rows : Fin 3 → Nat}
    (M : Matrix a b rows) (j : Fin b) : Triple a :=
  ⟨fun i => ⟨M.val i j, by
    have h : M.val i j ≤ ∑ k : Fin 3, M.val k j :=
      Finset.single_le_sum (fun k _ => Nat.zero_le (M.val k j)) (mem_univ i)
    rw [M.property.2 j] at h
    omega⟩, M.property.2 j⟩

private noncomputable def matrixQuotientEquiv {a b : Nat} {rows : Fin 3 → Nat}
    (R : Setoid (Matrix a b rows))
    (hR : ∀ M M', R.r M M' ↔
      ∃ τ : Equiv.Perm (Fin b), ∀ i j, M.val i (τ j) = M'.val i j) :
    Quotient R ≃ {m : Sym (Triple a) b // ∀ i, coordinateSum i m = Int.ofNat (rows i)} := by
  let pack (M : Matrix a b rows) :
      {m : Sym (Triple a) b // ∀ i, coordinateSum i m = Int.ofNat (rows i)} :=
    ⟨columns (matrixColumn M), fun i => by
      rw [columns_sum]
      change (∑ j, (M.val i j : Int)) = Int.ofNat (rows i)
      rw [← Nat.cast_sum, M.property.1 i]⟩
  have pack_eq (M M' : Matrix a b rows) : pack M = pack M' ↔ R.r M M' := by
    rw [Subtype.ext_iff, hR]
    change columns (matrixColumn M) = columns (matrixColumn M') ↔ _
    rw [columns_eq_iff]
    refine exists_congr fun τ => ⟨fun h i j => ?_, fun h j => ?_⟩
    · exact congrArg (fun t : Triple a => (t.val i).val) (h j)
    · apply Subtype.ext
      funext i
      exact Fin.ext (h i j)
  let forgetOrder := Quotient.lift pack (fun M M' h => (pack_eq M M').mpr h)
  refine Equiv.ofBijective forgetOrder ⟨?_, ?_⟩
  · intro q q' h
    revert h
    refine Quotient.inductionOn₂ q q' (fun M M' h => ?_)
    exact Quotient.sound ((pack_eq M M').mp h)
  · rintro ⟨m, hm⟩
    obtain ⟨f, rfl⟩ := columns_surjective a b m
    let M : Matrix a b rows :=
      ⟨fun i j => (f j).val i |>.val, ⟨fun i => by
          have hi := hm i
          rw [columns_sum] at hi
          change (∑ j, ((f j).val i).val : Int) = Int.ofNat (rows i) at hi
          rw [← Nat.cast_sum] at hi
          exact_mod_cast hi,
        fun j => (f j).property⟩⟩
    refine ⟨Quotient.mk R M, Subtype.ext ?_⟩
    change columns (matrixColumn M) = columns f
    congr 1
    funext j
    apply Subtype.ext
    funext i
    exact Fin.ext rfl

end FoulkesUnorderedTripleWeightsSupport

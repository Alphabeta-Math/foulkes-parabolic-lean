import Mathlib.Data.Finset.Sort
import TauCeti.RepresentationTheory.Symmetric.FrobeniusCharacteristic
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Bialternant
import TauCeti.RepresentationTheory.Induction.Permutation
import TauCeti.RepresentationTheory.Induction.FiniteDimensional.Adjunction
import TauCeti.GroupTheory.Perm.WreathProduct.Basic
import FoulkesThreeRow.ThirdWeightPolynomials
import FoulkesThreeRow.MackeyDoubleCosetMultiplicity
import FoulkesThreeRow.ParabolicIntersectionMatrices
set_option maxHeartbeats 2000000

open scoped BigOperators

namespace FoulkesUnorderedTripleWeightsSupport

open Finset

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
  rw [MulAction.fixedBy_inv]
  change _ = (Nat.card {q : Equiv.Perm (Fin n) ⧸ TauCeti.fiberSubgroup colour //
    g • q = q} : Complex)
  rw [TauCeti.card_fixedPoints_quotient_fiberSubgroup]
  apply congrArg (fun k : Nat => (k : Complex))
  apply congrArg Finset.card
  ext f
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  refine and_congr_right fun _ => forall_congr' fun i => ?_
  constructor
  · intro hf
    refine hf.trans ((hd i).symm.trans ?_)
    apply congrArg (fun t : Finset (Fin n) => t.card)
    ext x
    simp only [Finset.mem_filter]
  · intro hf
    refine hf.trans (Eq.trans ?_ (hd i))
    apply congrArg (fun t : Finset (Fin n) => t.card)
    ext x
    simp only [Finset.mem_filter]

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
    rw [← Fin.sort_univ, Finset.sort_eq]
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
      rw [← Nat.cast_sum, M.property.1 i]
      rfl⟩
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
          exact Int.ofNat_inj.mp hi,
        fun j => (f j).property⟩⟩
    refine ⟨Quotient.mk R M, Subtype.ext ?_⟩
    change columns (matrixColumn M) = columns f
    rfl

end FoulkesUnorderedTripleWeightsSupport

theorem UnorderedIntersectionTripleWeights : (
∀ (a b : Nat), 4 ≤ a → 4 ≤ b →
  let N := a * b
  let G := Equiv.Perm (Fin N)
  let reindex : Fin b × Fin a ≃ Fin N :=
    Equiv.trans finProdFinEquiv (finCongr (Nat.mul_comm b a))
  let H : Subgroup G :=
    MonoidHom.range (MonoidHom.comp (Equiv.permCongrHom reindex).toMonoidHom
      (TauCeti.WreathProduct.imprimitiveToPerm (Equiv.Perm (Fin a)) (Fin b) (Fin a)))
  let F : FDRep Complex G :=
    TauCeti.indFDRep (S := H) (FDRep.of (Representation.trivial Complex ↥H Complex))
  let χ := TauCeti.ClassFunction.ofFDRep F
  let characteristic : MvPolynomial (Fin 3) Complex :=
    letI : DecidableEq (Fin 3) := Classical.decEq (Fin 3)
    Finset.sum Finset.univ (fun shape : Nat.Partition N =>
      TauCeti.ClassFunction.characterPairing
        (TauCeti.ClassFunction.ofFDRep (TauCeti.spechtModuleℂ shape)) χ •
        TauCeti.schurPoly (Fin 3) Complex shape)
  let monomialWeight (c s : Int) : Complex :=
    let i := (N : Int) - s - c
    if 0 ≤ i ∧ 0 ≤ s ∧ 0 ≤ c then
      AddMonoidAlgebra.coeff characteristic
        (Finsupp.single (0 : Fin 3) i.toNat +
          Finsupp.single (1 : Fin 3) s.toNat + Finsupp.single (2 : Fin 3) c.toNat)
    else 0
  let Triple := { t : Fin 3 → Fin (a + 1) //
    Finset.sum Finset.univ (fun i => (t i).val) = a }
  let coordinateSum (i : Fin 3) (m : Sym Triple b) : Int :=
    Multiset.sum (Multiset.map (fun t : Triple => Int.ofNat (t.val i).val) (Sym.toMultiset m))
  ∀ (c s : Int),
    monomialWeight c s =
      (Fintype.card { m : Sym Triple b // coordinateSum 1 m = s ∧ coordinateSum 2 m = c } :
        Complex)
) :=
(by
  intro a b ha hb N G reindex H F χ characteristic monomialWeight Triple coordinateSum c s
  classical
  let L := Fin N
  let i₀ : Int := (N : Int) - s - c
  change (if 0 ≤ i₀ ∧ 0 ≤ s ∧ 0 ≤ c then
    AddMonoidAlgebra.coeff characteristic
      (Finsupp.single (0 : Fin 3) i₀.toNat +
        Finsupp.single (1 : Fin 3) s.toNat + Finsupp.single (2 : Fin 3) c.toNat)
    else 0) = _
  by_cases h : 0 ≤ i₀ ∧ 0 ≤ s ∧ 0 ≤ c
  · rw [ite_eq_left h]
    let d : Fin 3 →₀ Nat := Finsupp.single 0 i₀.toNat +
      Finsupp.single 1 s.toNat + Finsupp.single 2 c.toNat
    have hd₀ : d 0 = i₀.toNat := by simp [d]
    have hd₁ : d 1 = s.toNat := by simp [d]
    have hd₂ : d 2 = c.toNat := by simp [d]
    have hi₀ : (d 0 : Int) = i₀ := hd₀ ▸ Int.toNat_of_nonneg h.1
    have hi₁ : (d 1 : Int) = s := hd₁ ▸ Int.toNat_of_nonneg h.2.1
    have hi₂ : (d 2 : Int) = c := hd₂ ▸ Int.toNat_of_nonneg h.2.2
    have hdtotal : ∑ i, d i = Fintype.card L := by
      rw [Fin.sum_univ_three, Fintype.card_fin]
      apply Int.ofNat_inj.mp
      simp only [Int.natCast_add, hi₀, hi₁, hi₂]
      dsimp only [i₀]
      omega
    obtain ⟨colour, hcolour⟩ := TauCeti.exists_forall_card_filter_eq hdtotal
    let K := TauCeti.fiberSubgroup colour
    let P := FDRep.of (Representation.ofMulAction Complex G (G ⧸ K))
    change AddMonoidAlgebra.coeff characteristic d = _
    -- In §2 before Lemma 2 the colour sizes are the three exponents. The
    -- cycle formula extracts the pairing directly from the Schur sum shared
    -- with ThirdWeightPolynomials. Its plethysm and q-coefficient identities
    -- are separate from this colour-coset calculation.
    have hpair : AddMonoidAlgebra.coeff characteristic d =
        TauCeti.ClassFunction.characterPairing (TauCeti.ClassFunction.ofFDRep P) χ :=
      FoulkesUnorderedTripleWeightsSupport.coefficient_pairing F colour d hcolour
    -- Xiao's Mackey steps 1.1 and 2.1–5.1 and Frobenius reciprocity
    -- steps 1.1–2.1 enter through the registered double-coset count.
    have hmackey := MackeyDoubleCosetMultiplicity a b ha hb colour
    change TauCeti.ClassFunction.characterPairing (TauCeti.ClassFunction.ofFDRep P) χ =
      (Nat.card (DoubleCoset.Quotient (↑K : Set G) (↑H : Set G)) : Complex) at hmackey
    rw [hpair, hmackey]
    -- Xiao's Proposition 7.3 (§7.2, steps 1 and 2) gives the ordered matrix
    -- classification used by the registered supplier. Its unordered
    -- equivalence handles the full wreath subgroup and keeps empty rows.
    obtain ⟨_, _, unordered, _, _⟩ := ParabolicIntersectionMatrices a b ha hb colour
    let rows (i : Fin 3) := (Finset.univ.filter (fun x => colour x = i)).card
    have hm := Nat.card_congr (unordered.trans
      (FoulkesUnorderedTripleWeightsSupport.matrixQuotientEquiv
        (rows := rows) _ (fun _ _ => Iff.rfl)))
    rw [hm]
    -- A representative is read column by column. Matching the fibres of
    -- equal triples preserves their multiplicities, so the quotient counts
    -- each multiset once. The first row is forced by the sum of all entries.
    -- The 2020 NSF Dörfler–Ikenmeyer–Panova preprint (PDF p. 10, Prop. 4.5
    -- and p. 12, Prop. 4.8) uses [a]_q for a repeated third-weight-one
    -- contribution that has weight q^(2*j). At a=b=4 and λ=(11,3,2) the
    -- printed 3 differs from the six-term sum 14-10-9+5+4-3=1. The
    -- multiset count here records both copies before the later q-enumeration.
    have row0 : (rows 0 : Int) = i₀ := (congrArg Int.ofNat (hcolour 0)).trans hi₀
    have row1 : (rows 1 : Int) = s := (congrArg Int.ofNat (hcolour 1)).trans hi₁
    have row2 : (rows 2 : Int) = c := (congrArg Int.ofNat (hcolour 2)).trans hi₂
    have e := Equiv.subtypeEquivRight (p := fun m : Sym Triple b =>
        ∀ i, coordinateSum i m = Int.ofNat (rows i))
      (q := fun m => coordinateSum 1 m = s ∧ coordinateSum 2 m = c) (fun m => by
        constructor
        · intro hr
          exact ⟨(hr 1).trans row1, (hr 2).trans row2⟩
        · rintro ⟨hs, hc⟩ i
          have htotal := FoulkesUnorderedTripleWeightsSupport.total_coordinateSum m
          change ∑ j, coordinateSum j m = ((a * b : Nat) : Int) at htotal
          rw [Fin.sum_univ_three, hs, hc] at htotal
          fin_cases i
          · change coordinateSum 0 m = (rows 0 : Int)
            rw [row0]
            dsimp only [i₀]
            omega
          · exact hs.trans row1.symm
          · exact hc.trans row2.symm)
    exact congrArg (fun k : Nat => (k : Complex))
      ((Nat.card_congr e).trans Nat.card_eq_fintype_card)
  · rw [ite_eq_right h]
    have hempty : IsEmpty {m : Sym Triple b // coordinateSum 1 m = s ∧ coordinateSum 2 m = c} :=
      ⟨fun ⟨m, hs, hc⟩ => h (by
        have h₀ : 0 ≤ coordinateSum 0 m :=
          FoulkesUnorderedTripleWeightsSupport.coordinateSum_nonneg m 0
        have h₁ : 0 ≤ coordinateSum 1 m :=
          FoulkesUnorderedTripleWeightsSupport.coordinateSum_nonneg m 1
        have h₂ : 0 ≤ coordinateSum 2 m :=
          FoulkesUnorderedTripleWeightsSupport.coordinateSum_nonneg m 2
        have htotal := FoulkesUnorderedTripleWeightsSupport.total_coordinateSum m
        change ∑ j, coordinateSum j m = ((a * b : Nat) : Int) at htotal
        rw [Fin.sum_univ_three, hs, hc] at htotal
        rw [hs] at h₁
        rw [hc] at h₂
        exact ⟨by dsimp only [i₀]; omega, h₁, h₂⟩)⟩
    rw [@Fintype.card_eq_zero _ _ hempty, Nat.cast_zero])

#print axioms UnorderedIntersectionTripleWeights

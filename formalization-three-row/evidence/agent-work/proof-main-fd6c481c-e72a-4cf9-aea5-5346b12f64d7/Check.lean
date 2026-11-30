import Mathlib.GroupTheory.DoubleCoset
import TauCeti.RepresentationTheory.Symmetric.FrobeniusCharacteristic
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Bialternant
import TauCeti.RepresentationTheory.Induction.Permutation
import TauCeti.RepresentationTheory.Induction.FiniteDimensional.Adjunction
import TauCeti.GroupTheory.Perm.WreathProduct.Basic
import FoulkesThreeRow.FoulkesPermutationModule
import FoulkesThreeRow.ComplexCharacterFrobeniusReciprocity
import FoulkesThreeRow.TrivialInductionCosetPermutation

set_option maxHeartbeats 2000000

-- Alphabeta Math, Mackey double-coset formula, steps 1.1 and 2.1–4.1:
-- for the trivial inducing representation the support index is already a set of
-- orbits. We identify it on the diagonal product of the coset spaces. The slice
-- map sends g to the orbit of (K,gH), and moving (xK,yH) by x⁻¹ gives the inverse
-- label Kx⁻¹yH. The slice proof adapts TauCeti.GroupTheory.DoubleCoset.Orbits,
-- copyright 2026 The Tau Ceti contributors, Apache-2.0, at
-- b2350004c40546f72a9ed4f47921b94b9517174e.
private theorem mackey_card_diagonal_orbits {G : Type*} [Group G] (K H : Subgroup G) :
    Nat.card (MulAction.orbitRel.Quotient G ((G ⧸ K) × (G ⧸ H))) =
      Nat.card (DoubleCoset.Quotient (↑K : Set G) (↑H : Set G)) := by
  let slice (g : G) : MulAction.orbitRel.Quotient G ((G ⧸ K) × (G ⧸ H)) :=
    Quotient.mk'' (((1 : G) : G ⧸ K), (g : G ⧸ H))
  have slice_eq {a b : G} : slice a = slice b ↔ DoubleCoset.mk K H a = DoubleCoset.mk K H b := by
    dsimp only [slice]
    rw [Quotient.eq'', eq_comm, DoubleCoset.eq]
    constructor
    · rintro ⟨g, hg⟩
      obtain ⟨hgK, hgH⟩ := Prod.ext_iff.mp hg
      have hgK' : g ∈ K := by
        simpa using K.inv_mem (QuotientGroup.eq.mp hgK)
      exact ⟨g, hgK', (g * b)⁻¹ * a, QuotientGroup.eq.mp hgH, by simp [mul_assoc]⟩
    · rintro ⟨k, hk, h, hh, rfl⟩
      refine ⟨k, Prod.ext ?_ ?_⟩
      · exact QuotientGroup.eq.mpr (by simpa using K.inv_mem hk)
      · exact QuotientGroup.eq.mpr (by simpa [mul_assoc] using hh)
  let fromDoubleCoset : DoubleCoset.Quotient (↑K : Set G) (↑H : Set G) →
      MulAction.orbitRel.Quotient G ((G ⧸ K) × (G ⧸ H)) :=
    Quotient.lift slice (fun _ _ h => slice_eq.mpr (Quotient.sound h))
  have injective : Function.Injective fromDoubleCoset := by
    intro x y
    exact Quotient.inductionOn₂ x y (fun _ _ h => slice_eq.mp h)
  have surjective : Function.Surjective fromDoubleCoset := by
    intro orbit
    refine Quotient.inductionOn orbit ?_
    rintro ⟨x, y⟩
    refine QuotientGroup.induction_on x fun a => QuotientGroup.induction_on y fun b => ?_
    refine ⟨DoubleCoset.mk K H (a⁻¹ * b), Quotient.sound ⟨a⁻¹, Prod.ext ?_ ?_⟩⟩
    · simp
    · simp
  exact (Nat.card_congr (Equiv.ofBijective fromDoubleCoset ⟨injective, surjective⟩)).symm

private theorem mackey_coset_character_pairing {G : Type} [Group G] [Fintype G]
    (K H : Subgroup G) :
    TauCeti.ClassFunction.characterPairing
        (TauCeti.ClassFunction.ofFDRep
          (FDRep.of (Representation.ofMulAction Complex G (G ⧸ K))))
        (TauCeti.ClassFunction.ofFDRep
          (TauCeti.indFDRep (S := H) (FDRep.of (Representation.trivial Complex ↥H Complex)))) =
      (Nat.card (DoubleCoset.Quotient (↑K : Set G) (↑H : Set G)) : Complex) := by
  classical
  -- Alphabeta Math, induction of the trivial representation, steps 1.1–4.1.
  -- The registered isomorphism uses a shrunken carrier. Its intertwiner
  -- transports the character back to the ordinary left-coset permutation model.
  obtain ⟨i⟩ := TrivialInductionCosetPermutation G H
  let X := G ⧸ K
  let Y := G ⧸ H
  have fixed_product (g : G) :
      Nat.card (MulAction.fixedBy (X × Y) g) =
        Nat.card (MulAction.fixedBy X g) * Nat.card (MulAction.fixedBy Y g) := by
    have fixed_eq : MulAction.fixedBy (X × Y) g =
        MulAction.fixedBy X g ×ˢ MulAction.fixedBy Y g := by
      ext p
      simp [MulAction.mem_fixedBy, Prod.ext_iff, Set.mem_prod]
    rw [fixed_eq, Nat.card_congr (Equiv.Set.prod _ _), Nat.card_prod]
  -- Frobenius reciprocity steps 1.1–2.1 and Mackey steps 4.1–5.1 yield one
  -- trivial contribution per support summand. Here the same count comes from
  -- the Burnside average on the product of the two finite coset sets.
  -- The fixed-point calculation adapts TauCeti's DoubleCosetPairing and Burnside
  -- sources (same revision and license as above) to the cached Mathlib Burnside
  -- theorem and the FDRep pairing. The exact TauCeti modules lack cached artifacts.
  -- The owner's OrdinaryMackeyDecomposition is checked at Mathlib 65d730f.
  -- That route would need a compatible import, a section of the double-coset
  -- projection, and comparison with finite-dimensional induction.
  rw [TauCeti.ClassFunction.characterPairing_ofFDRep, FDRep.char_iso i]
  have summand (g : G) :
      (FDRep.of (Representation.ofMulAction Complex G X)).character g *
          (FDRep.ofShrink (Representation.ofMulAction Complex G Y)).character g⁻¹ =
        (Nat.card (MulAction.fixedBy (X × Y) g) : Complex) := by
    change (Representation.ofMulAction Complex G X).character g *
          (FDRep.ofShrink (Representation.ofMulAction Complex G Y)).character g⁻¹ = _
    rw [FDRep.character_ofShrink, TauCeti.char_ofMulAction, TauCeti.char_ofMulAction,
      fixed_product, Nat.cast_mul, ← MulAction.fixedBy_inv Y g]
    rfl
  rw [Finset.sum_congr rfl (fun g _ => summand g), ← Nat.cast_sum]
  let : Fintype (X × Y) := Fintype.ofFinite _
  let : Fintype (MulAction.orbitRel.Quotient G (X × Y)) := Fintype.ofFinite _
  have burnside : (∑ g : G, Nat.card (MulAction.fixedBy (X × Y) g)) =
      Nat.card (MulAction.orbitRel.Quotient G (X × Y)) * Nat.card G := by
    simpa only [Nat.card_eq_fintype_card] using
      (MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group G (X × Y))
  have order_ne_zero : (Nat.card G : Complex) ≠ 0 := by
    exact_mod_cast (Nat.card_pos (α := G)).ne'
  rw [burnside, mackey_card_diagonal_orbits K H, Nat.cast_mul,
    mul_comm _ (Nat.card G : Complex), inv_mul_cancel_left₀ order_ne_zero]

theorem MackeyDoubleCosetMultiplicity : (
∀ (a b : Nat), 4 ≤ a → 4 ≤ b →
  ∀ (color : Fin (a * b) → Fin 3),
    let L := Fin (a * b)
    let G := Equiv.Perm L
    let K : Subgroup G := TauCeti.fiberSubgroup color
    let reindex : Fin b × Fin a ≃ L :=
      Equiv.trans finProdFinEquiv (finCongr (Nat.mul_comm b a))
    let H : Subgroup G :=
      MonoidHom.range (MonoidHom.comp (Equiv.permCongrHom reindex).toMonoidHom
        (TauCeti.WreathProduct.imprimitiveToPerm (Equiv.Perm (Fin a)) (Fin b) (Fin a)))
    let P : FDRep Complex G :=
      FDRep.of (Representation.ofMulAction Complex G (HasQuotient.Quotient G K))
    let F : FDRep Complex G :=
      TauCeti.indFDRep (S := H) (FDRep.of (Representation.trivial Complex ↥H Complex))
    TauCeti.ClassFunction.characterPairing
        (TauCeti.ClassFunction.ofFDRep P) (TauCeti.ClassFunction.ofFDRep F) =
      (Nat.card (DoubleCoset.Quotient (↑K : Set G) (↑H : Set G)) : Complex)
) :=
(by
  intro a b _ _ color L G K reindex H P F
  -- The coloring and the imprimitive wreath action supply the two subgroups
  -- of the finite permutation group in the article's §2 orbit argument.
  -- The repeated-weight defect discussed in §5 concerns the later coefficient
  -- calculation. The 2020 NSF Dörfler–Ikenmeyer–Panova copy (PDF p. 10, Prop. 4.5
  -- and p. 12, Prop. 4.8) uses [a]_q for repeated exponents j, whose weight is
  -- q^(2*j). At a=b=4 and λ=(11,3,2) the printed 3 differs from the Weyl sum
  -- 14-10-9+5+4-3=1. The argument here uses the coset actions directly.
  exact mackey_coset_character_pairing K H)

#print axioms MackeyDoubleCosetMultiplicity

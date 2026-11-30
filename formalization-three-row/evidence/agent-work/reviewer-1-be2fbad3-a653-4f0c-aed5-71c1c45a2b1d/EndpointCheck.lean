import TauCeti.RepresentationTheory.Symmetric.FrobeniusCharacteristic
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Bialternant
import TauCeti.RepresentationTheory.Induction.Permutation
import TauCeti.RepresentationTheory.Induction.FiniteDimensional.Adjunction
import TauCeti.GroupTheory.Perm.WreathProduct.Basic

noncomputable def FoulkesPermutationModule : Prop :=
  ∀ (a b : Nat), 4 ≤ a → 4 ≤ b →
    let N := a * b
    let L := Fin N
    let G := Equiv.Perm L
    let reindex : Fin b × Fin a ≃ L :=
      Equiv.trans finProdFinEquiv (finCongr (Nat.mul_comm b a))
    let H : Subgroup G :=
      MonoidHom.range (MonoidHom.comp (Equiv.permCongrHom reindex).toMonoidHom
        (TauCeti.WreathProduct.imprimitiveToPerm (Equiv.Perm (Fin a)) (Fin b) (Fin a)))
    let F : FDRep Complex G :=
      TauCeti.indFDRep (S := H) (FDRep.of (Representation.trivial Complex ↥H Complex))
    let IsBlockPartition : Finset (Finset L) → Prop := fun P =>
      P.card = b ∧
        (∀ B ∈ P, Finset.card B = a) ∧
        (∀ B ∈ P, ∀ C ∈ P, B ≠ C → Disjoint B C) ∧
        (∀ x : L, ∃ B ∈ P, x ∈ B)
    let X := Subtype IsBlockPartition
    let relabel : G → Finset (Finset L) → Finset (Finset L) := fun σ P =>
      Finset.map (Equiv.finsetCongr σ).toEmbedding P
    let relabel_closed (σ : G) (P : X) : IsBlockPartition (relabel σ P.val) := by
      obtain ⟨hcount, hsize, hdisjoint, hcover⟩ := P.property
      refine ⟨(Finset.card_map _).trans hcount, ?_, ?_, ?_⟩
      · intro B hB
        obtain ⟨B₀, hB₀, rfl⟩ := Finset.mem_map.mp hB
        exact (Finset.card_map _).trans (hsize B₀ hB₀)
      · intro B hB C hC hne
        obtain ⟨B₀, hB₀, rfl⟩ := Finset.mem_map.mp hB
        obtain ⟨C₀, hC₀, rfl⟩ := Finset.mem_map.mp hC
        exact (Finset.disjoint_map σ.toEmbedding).2
          (hdisjoint B₀ hB₀ C₀ hC₀ (fun h => hne (congrArg (Equiv.finsetCongr σ) h)))
      · intro x
        obtain ⟨B, hB, hx⟩ := hcover (σ.symm x)
        exact ⟨Equiv.finsetCongr σ B, Finset.mem_map_of_mem _ hB, Finset.mem_map_equiv.mpr hx⟩
    letI : MulAction G X :=
      { smul := fun σ P => ⟨relabel σ P.val, relabel_closed σ P⟩
        one_smul := fun P => by
          apply Subtype.ext
          change relabel (Equiv.refl L) P.val = P.val
          simp [relabel]
        mul_smul := fun σ τ P => by
          apply Subtype.ext
          change relabel (Equiv.trans τ σ) P.val = relabel σ (relabel τ P.val)
          simp only [relabel, Finset.map_map]
          exact congrArg (fun e : Finset L ≃ Finset L => Finset.map e.toEmbedding P.val)
            (Equiv.finsetCongr_trans τ σ).symm }
    letI : Finite X := Finite.of_injective Subtype.val Subtype.val_injective
    let P : FDRep Complex G := FDRep.of (Representation.ofMulAction Complex G X)
    let m : Nat.Partition N → Nat := fun shape =>
      Module.finrank Complex (Quiver.Hom (TauCeti.spechtModuleℂ shape) F)
    Nonempty (CategoryTheory.Iso P F) ∧
      ∀ shape : Nat.Partition N, m shape = Module.finrank Complex (Quiver.Hom (TauCeti.spechtModuleℂ shape) P)

#print axioms FoulkesPermutationModule

#print axioms TauCeti.spechtModuleℂ
#print axioms TauCeti.indFDRep
#print axioms TauCeti.WreathProduct.imprimitiveToPerm
#print axioms Representation.ofMulAction

import TauCeti.RepresentationTheory.Symmetric.Specht.Complex
import TauCeti.GroupTheory.Perm.Inversion
import Mathlib.Data.Nat.Interval

def endpointType : Type :=
  (n : Nat) → (λ : Nat.Partition n) →
    let D := YoungDiagram.ofPartition λ
    let G := Equiv.Perm (Fin D.card)
    let T := TauCeti.YoungTableau D
    let L := Set.Icc (1 : Nat) n
    let M := TauCeti.permutationModule (R := Complex) (TauCeti.shapePartition D)
    let B := G ⧸ TauCeti.youngSubgroup (TauCeti.shapePartition D)
    letI (t : T) : DecidablePred (fun g : G => g ∈ TauCeti.YoungTableau.colSubgroup t) :=
      Classical.decPred _
    Σ V : FDRep Complex (Equiv.Perm (Fin n)),
    Σ S : Subrepresentation M.ρ,
    Σ κ : T → MonoidAlgebra Complex G,
    Σ e : T → M.V,
    { ι : L ≃o Fin n //
      (∀ i : L, (ι i).val = i.val - 1) ∧
      (∀ σ : Equiv.Perm L,
        (Finset.univ.inversions σ).map (ι.toEquiv.prodCongr ι.toEquiv).toEmbedding =
          Finset.univ.inversions (ι.toEquiv.permCongr σ)) ∧
      (∀ σ : Equiv.Perm L,
        Equiv.Perm.sign (ι.toEquiv.permCongr σ) =
          (-1 : Intˣ) ^ (Finset.univ.inversions σ).card) ∧
      (∀ σ : G, Equiv.Perm.sign σ = (-1 : Intˣ) ^ (Finset.univ.inversions σ).card) ∧
      (∀ (σ : G) (t : T),
        TauCeti.YoungTableau.tabloid (TauCeti.YoungTableau.relabel σ t) =
          σ • TauCeti.YoungTableau.tabloid t) ∧
      (∀ (σ : G) (b : B),
        M.ρ σ (MonoidAlgebra.single b (1 : Complex)) =
          MonoidAlgebra.single (σ • b) (1 : Complex)) ∧
      (∀ t : T, κ t =
        Finset.sum Finset.univ (fun γ : TauCeti.YoungTableau.colSubgroup t =>
          ((Equiv.Perm.sign (γ : G) : Int) : Complex) • MonoidAlgebra.of Complex G (γ : G))) ∧
      (∀ t : T, e t =
        M.ρ.asAlgebraHom (κ t) (MonoidAlgebra.single (TauCeti.YoungTableau.tabloid t) 1)) ∧
      S.toSubmodule = Submodule.span Complex (Set.range e) ∧
      V = FDRep.of (S.toRepresentation.comp
        (finCongr (YoungDiagram.card_ofPartition λ).symm).permCongrHom.toMonoidHom) ∧
      (∀ t : T, TauCeti.YoungTableau.colSubgroup t ⊓ TauCeti.YoungTableau.rowSubgroup t = ⊥) ∧
      (∀ t : T, Function.Injective (fun γ : TauCeti.YoungTableau.colSubgroup t =>
        (γ : G) • TauCeti.YoungTableau.tabloid t)) ∧
      (∀ t : T, (MonoidAlgebra.coeff (e t) (TauCeti.YoungTableau.tabloid t) : Complex) = 1) ∧
      (∀ t : T, e t ≠ 0) ∧
      (n = 0 →
        (∀ σ : Equiv.Perm L, σ = 1) ∧
        (∀ σ : Equiv.Perm (Fin n), σ = 1 ∧ Equiv.Perm.sign σ = 1) ∧
        (∀ t : T, TauCeti.YoungTableau.colSubgroup t = ⊥ ∧ κ t = 1 ∧
          e t = MonoidAlgebra.single (TauCeti.YoungTableau.tabloid t) (1 : Complex)) ∧
        Nonempty (S.toSubmodule ≃ₗ[Complex] Complex)) }

#check TauCeti.YoungTableau.columnAntisymmetrizer_def
#check TauCeti.YoungTableau.decidablePredMemColSubgroup
#check TauCeti.YoungTableau.columnAntisymmetrizer_eq_one
#check Representation.ofMulAction_single
#check Finset.mem_inversions
#check OrderIso.lt_iff_lt
#check Finset.map_eq_iff_eq_isImage
#check Finset.mem_map_equiv
#check FiniteDimensional.nonempty_linearEquiv_of_finrank_eq_one
#check Module.finrank_span_singleton
#check Equiv.permCongr_apply
#check Finset.card_map
#check Set.range_eq_singleton
#check Finset.univ

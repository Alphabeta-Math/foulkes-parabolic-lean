import TauCeti.RepresentationTheory.Symmetric.Specht.Module
import Mathlib.Basic.Complex.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Order.Interval.Finset.Nat
noncomputable section
open scoped Classical
def reviewedEndpointType :=
(n : Nat) → (shape : Nat.Partition n) →
  let D := YoungDiagram.ofPartition shape
  let G := Equiv.Perm (Fin D.card)
  let T := TauCeti.YoungTableau D
  let L := Set.Icc (1 : Nat) n
  let inversions {A : Type} [Fintype A] [LinearOrder A] (σ : Equiv.Perm A) :=
    Finset.univ.filter (fun p : A × A => p.1 < p.2 ∧ σ p.2 < σ p.1)
  let M := TauCeti.permutationModule (R := Complex) (TauCeti.shapePartition D)
  let B := G ⧸ TauCeti.youngSubgroup (TauCeti.shapePartition D)
  letI _decCol (t : T) : DecidablePred (fun g : G => g ∈ TauCeti.YoungTableau.colSubgroup t) :=
    Classical.decPred _
  Σ V : FDRep Complex (Equiv.Perm (Fin n)),
  Σ S : Subrepresentation M.ρ,
  Σ κ : T → MonoidAlgebra Complex G,
  Σ e : T → M.V,
  { ι : L ≃o Fin n //
    (∀ i : L, (ι i).val = i.val - 1) ∧
    (∀ σ : Equiv.Perm L,
      (inversions σ).map (ι.toEquiv.prodCongr ι.toEquiv).toEmbedding =
        inversions (ι.toEquiv.permCongr σ)) ∧
    (∀ σ : Equiv.Perm L,
      Equiv.Perm.sign (ι.toEquiv.permCongr σ) =
        Equiv.Perm.sign σ ∧
      Equiv.Perm.sign σ = (-1 : Intˣ) ^ (inversions σ).card) ∧
    (∀ σ : G, Equiv.Perm.sign σ = (-1 : Intˣ) ^ (inversions σ).card) ∧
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
      (finCongr (YoungDiagram.card_ofPartition shape).symm).permCongrHom.toMonoidHom) ∧
    (∀ t : T, TauCeti.YoungTableau.colSubgroup t ⊓ TauCeti.YoungTableau.rowSubgroup t = ⊥) ∧
    (∀ t : T, Function.Injective (fun γ : TauCeti.YoungTableau.colSubgroup t =>
      (γ : G) • TauCeti.YoungTableau.tabloid t)) ∧
    (∀ t : T, (MonoidAlgebra.coeff (e t) (TauCeti.YoungTableau.tabloid t) : Complex) = 1) ∧
    (∀ t : T, e t ≠ 0) ∧
    (n = 0 →
      (∀ σ : Equiv.Perm L, σ = 1 ∧ Equiv.Perm.sign σ = 1) ∧
      (∀ σ : Equiv.Perm (Fin n), σ = 1 ∧ Equiv.Perm.sign σ = 1) ∧
      (∃ t₀ : T, ∀ t : T, t = t₀) ∧
      (∀ t : T, TauCeti.YoungTableau.colSubgroup t = ⊥ ∧ κ t = 1 ∧
        e t = MonoidAlgebra.single (TauCeti.YoungTableau.tabloid t) (1 : Complex)) ∧
      Nonempty (S.toSubmodule ≃ₗ[Complex] Complex)) }
#check reviewedEndpointType
#print axioms reviewedEndpointType

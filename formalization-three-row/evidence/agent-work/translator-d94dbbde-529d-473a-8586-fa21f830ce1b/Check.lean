import Mathlib.GroupTheory.DoubleCoset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Logic.Equiv.Fin.Basic
import TauCeti.GroupTheory.Perm.FiberSubgroup
import TauCeti.GroupTheory.Perm.WreathProduct.Basic

def ParabolicIntersectionMatrices : Prop :=
  ∀ (a b : Nat), 4 ≤ a → 4 ≤ b →
    let N := a * b
    let L := Fin N
    let G := Equiv.Perm L
    ∀ colour : L → Fin 3,
      let reindex : Fin b × Fin a ≃ L :=
        Equiv.trans finProdFinEquiv (finCongr (Nat.mul_comm b a))
      let block : L → Fin b := fun x => (Equiv.symm reindex x).1
      let K : Subgroup G := TauCeti.fiberSubgroup colour
      let P : Subgroup G := TauCeti.fiberSubgroup block
      let H : Subgroup G :=
        MonoidHom.range (MonoidHom.comp
          (MulEquiv.toMonoidHom (Equiv.permCongrHom reindex))
          (TauCeti.WreathProduct.imprimitiveToPerm (Equiv.Perm (Fin a)) (Fin b) (Fin a)))
      let rows : Fin 3 → Finset L := fun i =>
        Finset.filter (fun x => colour x = i) Finset.univ
      let blocks : Fin b → Finset L := fun j =>
        Finset.filter (fun x => block x = j) Finset.univ
      let Ordered := { M : Fin 3 → Fin b → Nat //
        (∀ i, Finset.sum Finset.univ (M i) = Finset.card (rows i)) ∧
        (∀ j, Finset.sum Finset.univ (fun i => M i j) = a) }
      let columnRel : Setoid Ordered :=
        { r := fun M M' => ∃ τ : Equiv.Perm (Fin b),
            ∀ i j, M.val i (τ j) = M'.val i j
          iseqv := {
            refl := fun _ => ⟨Equiv.refl (Fin b), fun _ _ => rfl⟩
            symm := fun {M _M'} ⟨τ, hτ⟩ =>
              ⟨Equiv.symm τ, fun i j =>
                Eq.trans (Eq.symm (hτ i (Equiv.symm τ j)))
                  (congrArg (M.val i) (Equiv.apply_symm_apply τ j))⟩
            trans := fun {_M _M' _M''} ⟨τ, hτ⟩ ⟨υ, hυ⟩ =>
              ⟨Equiv.trans υ τ, fun i j => Eq.trans (hτ i (υ j)) (hυ i j)⟩ } }
      P ≤ H ∧
        ∃ (ordered : DoubleCoset.Quotient (K : Set G) (P : Set G) ≃ Ordered)
          (unordered : DoubleCoset.Quotient (K : Set G) (H : Set G) ≃ Quotient columnRel),
          (∀ (g : G) i j, (ordered (DoubleCoset.mk K P g)).val i j =
            Finset.card (rows i ∩ Finset.map (Equiv.toEmbedding g) (blocks j))) ∧
          (∀ g : G, unordered (DoubleCoset.mk K H g) =
            Quotient.mk columnRel (ordered (DoubleCoset.mk K P g)))

#print axioms ParabolicIntersectionMatrices

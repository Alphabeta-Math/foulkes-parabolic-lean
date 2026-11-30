import TauCeti.RepresentationTheory.Symmetric.Specht.Complex
import TauCeti.RepresentationTheory.Induction.FiniteDimensional.Basic
import TauCeti.GroupTheory.Perm.WreathProduct.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Range
import Mathlib.Logic.Equiv.Fin.Basic

noncomputable def BlockSizeFourPairCount : Prop :=
  ∀ (b r : Nat) (hb : 4 ≤ b) (hr : 2 ≤ r) (hupper : r ≤ 2 * b - 1),
    let N := 4 * b
    let first := N - r - 2
    let shape : Nat.Partition N :=
      Nat.Partition.ofSums N (↑[first, r, 2] : Multiset Nat) (by
        simp only [Multiset.sum_coe, List.sum_cons, List.sum_nil, add_zero]
        dsimp only [first, N]
        omega)
    let G := Equiv.Perm (Fin N)
    let reindex : Fin b × Fin 4 ≃ Fin N :=
      Equiv.trans finProdFinEquiv (finCongr (Nat.mul_comm b 4))
    let H : Subgroup G :=
      MonoidHom.range (MonoidHom.comp (MulEquiv.toMonoidHom (Equiv.permCongrHom reindex))
        (TauCeti.WreathProduct.imprimitiveToPerm (Equiv.Perm (Fin 4)) (Fin b) (Fin 4)))
    let F : FDRep Complex G :=
      TauCeti.indFDRep (S := H) (FDRep.of (Representation.trivial Complex ↥H Complex))
    let pairs : Finset (Nat × Nat) :=
      Finset.filter (fun p : Nat × Nat =>
        let t : Int := (r : Int) - 2 - 2 * (p.1 : Int) - 2 * (p.2 : Int)
        0 ≤ t ∧ t ≤ Min.min (2 * (b : Int) - 6 - 4 * (p.1 : Int))
          (2 * (b : Int) - 4 * (p.2 : Int)))
        (Finset.product (Finset.range ((b - 3) / 2 + 1)) (Finset.range (b / 2 + 1)))
    Module.finrank Complex (Quiver.Hom (TauCeti.spechtModuleℂ shape) F) = Finset.card pairs

#print axioms BlockSizeFourPairCount

private theorem mem_pair_filter (b : Nat) (p : Nat × Nat)
    (predicate : Nat × Nat → Prop) [DecidablePred predicate] :
    p ∈ Finset.filter predicate
      (Finset.product (Finset.range ((b - 3) / 2 + 1)) (Finset.range (b / 2 + 1))) ↔
      2 * p.1 ≤ b - 3 ∧ 2 * p.2 ≤ b ∧ predicate p := by
  simp only [Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product,
    Finset.mem_range, Nat.lt_succ_iff,
    Nat.le_div_iff_mul_le (by decide : 0 < (2 : Nat)), Nat.mul_comm _ 2, and_assoc]

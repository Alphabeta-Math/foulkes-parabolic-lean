import TauCeti.RepresentationTheory.Symmetric.FrobeniusCharacteristic
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Bialternant
import TauCeti.RepresentationTheory.Induction.Permutation
import TauCeti.RepresentationTheory.Induction.FiniteDimensional.Adjunction
import TauCeti.GroupTheory.Perm.WreathProduct.Basic

noncomputable def reviewedEndpoint : Prop := by
  classical
  exact (
    ∀ (a b r : Nat) (_ha : 4 ≤ a) (_hb : 4 ≤ b) (hr : 2 ≤ r)
        (hbound : 2 * r + 2 ≤ a * b),
      let N := a * b
      let first := N - r - 2
      let shape : Nat.Partition N :=
        Nat.Partition.ofSums N (↑[first, r, 2] : Multiset Nat) (by
          simp only [Multiset.sum_coe, List.sum_cons, List.sum_nil, add_zero]
          dsimp only [first, N]
          omega)
      let G := Equiv.Perm (Fin N)
      let reindex : Fin b × Fin a ≃ Fin N :=
        Equiv.trans finProdFinEquiv (finCongr (Nat.mul_comm b a))
      let H : Subgroup G :=
        MonoidHom.range (MonoidHom.comp (MulEquiv.toMonoidHom (Equiv.permCongrHom reindex))
          (TauCeti.WreathProduct.imprimitiveToPerm (Equiv.Perm (Fin a)) (Fin b) (Fin a)))
      let F : FDRep Complex G :=
        TauCeti.indFDRep (S := H) (FDRep.of (Representation.trivial Complex ↥H Complex))
      let m : Nat := Module.finrank Complex (Quiver.Hom (TauCeti.spechtModuleℂ shape) F)
      let gaussianInt : Nat → Nat → Polynomial Int :=
        Nat.rec (motive := fun _ => Nat → Polynomial Int)
          (fun
            | 0 => 1
            | _ + 1 => 0)
          (fun _ previous => fun
            | 0 => 1
            | k + 1 => previous k + (Polynomial.X : Polynomial Int) ^ (k + 1) * previous (k + 1))
      let gaussian : Nat → Nat → Polynomial Rat :=
        fun u v => Polynomial.map (Int.castRingHom Rat) (gaussianInt u v)
      let toComplex := Polynomial.map (Rat.castHom Complex)
      let q : Polynomial Complex := Polynomial.X
      (m : Complex) =
        AddMonoidAlgebra.coeff
          ((1 - q) * toComplex (gaussian (b - 1) 2) * toComplex (gaussian (a + b - 2) b))
          (r - 2)
  )

#print axioms reviewedEndpoint

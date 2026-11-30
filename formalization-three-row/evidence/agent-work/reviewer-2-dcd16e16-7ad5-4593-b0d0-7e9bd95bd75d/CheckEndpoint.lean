import Mathlib.Basic.Complex.Basic
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Basis

noncomputable def endpoint : Prop :=
∀ (n d : Nat) (_hThree : 3 ≤ d) (hDegree : n ≤ d)
    (p : TauCeti.symmetricHomogeneousSubmodule (Fin d) Complex n),
  ∃ q : TauCeti.symmetricHomogeneousSubmodule (Fin 3) Complex n,
    (q : MvPolynomial (Fin 3) Complex) =
      MvPolynomial.aeval
        (fun i : Fin d =>
          if hi : i.val < 3 then MvPolynomial.X (⟨i.val, hi⟩ : Fin 3) else 0)
        (p : MvPolynomial (Fin d) Complex) ∧
    ∀ μ : {ν : Nat.Partition n // Multiset.card (Nat.Partition.parts ν) ≤ Fintype.card (Fin 3)},
      (TauCeti.schurPolyBasis (Fin 3) Complex n).repr q μ =
        (TauCeti.schurPolyBasis (Fin d) Complex n).repr p
          ⟨μ.val, by simpa only [Fintype.card_fin] using
            Nat.le_trans (Nat.Partition.card_parts_le μ.val) hDegree⟩

#check @TauCeti.schurPolyBasis
#check @TauCeti.coe_schurPolyBasis
#check @TauCeti.symmetricHomogeneousSubmodule
#print axioms endpoint

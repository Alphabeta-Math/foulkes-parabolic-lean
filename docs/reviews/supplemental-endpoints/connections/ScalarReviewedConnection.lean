import FoulkesBranching.MolevCapelliScalarAction
attribute [local instance 100] LieRing.ofAssociativeRing
 theorem ScalarReviewedConnection : (
∀ (m : Nat) (V : Type*) [AddCommGroup V] [Module Complex V]
    (D : Matrix (Fin m) (Fin m) Complex →ₗ⁅Complex⁆ Module.End Complex V)
    (γ : Fin m → Complex) (top : V),
  let X : Fin m → Fin m → Module.End Complex V := fun i j => D (Matrix.single i j 1)
  top ≠ 0 →
  (∀ i, X i i top = γ i • top) →
  (∀ i j, i < j → X i j top = 0) →
  (∀ W : Submodule Complex V, top ∈ W →
    (∀ i j (v : V), v ∈ W → X i j v ∈ W) → W = ⊤) →
  ∀ (u : Complex) (v : V),
    let C : Module.End Complex V := ∑ σ : Equiv.Perm (Fin m),
      (((Equiv.Perm.sign σ : ℤˣ) : Int) : Complex) •
        (List.ofFn fun j : Fin m =>
          X (σ j) j + if σ j = j then (u - (j.val : Complex)) • 1 else 0).prod
    C v = (∏ j : Fin m, (u + γ j - (j.val : Complex))) • v
) := by
  exact MolevCapelliScalarAction
#print axioms ScalarReviewedConnection

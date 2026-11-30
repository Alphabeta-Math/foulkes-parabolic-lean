import FoulkesBranching.MolevCapelliScalarAction
import FoulkesBranching.MolevCapelliRaiseLowerEvaluation
import FoulkesBranching.MolevNormalizedLowererHighestness
import Mathlib.Logic.Equiv.Fin.Rotate

open MolevCapelliEvaluationSupport

section
attribute [local instance 100] LieRing.ofAssociativeRing
variable {n : Nat} {V : Type*} [AddCommGroup V] [Module Complex V]
variable (D : MatrixAction n V) (γ : Fin (n + 2) → Int) (top v : V)
variable (ht : top ≠ 0)
variable (hd : ∀ j, root D j j top = (γ j : Complex) • top)
variable (hp : ∀ j k, j < k → root D j k top = 0)
variable (hc : ∀ W : Submodule Complex V, top ∈ W →
  (∀ j k (w : V), w ∈ W → root D j k w ∈ W) → W = ⊤)
variable (μ : Fin (n + 1) → Int) (ha : Antitone μ) (hh : LeviHighest D μ v)
variable (i a b : Fin (n + 1)) (hab : a < b)

#check (MolevCapelliScalarAction (n + 2) V D (fun j => (γ j : Complex)) top ht hd hp hc
  (1 - ((μ i : Complex) - (i.val : Complex))) v :
  capelli D (1 - ((μ i : Complex) - (i.val : Complex))) v =
    (∏ j : Fin (n + 2), (1 - ((μ i : Complex) - (i.val : Complex)) +
      (γ j : Complex) - (j.val : Complex))) • v)
#check (MolevCapelliRaiseLowerEvaluation D μ v ha hh i :
  capelli D (1 - ((μ i : Complex) - (i.val : Complex))) v =
    (-1 : Complex) ^ (n + 1) • raiser D i (lowerer D i v))
#check (MolevNormalizedLowererHighestness D μ v hh i a b hab :
  root D a.castSucc b.castSucc (lowerer D i v) = 0)
#check (D.comp (Matrix.reindexLieEquiv (finRotate (n + 2))).toLieHom : MatrixAction n V)

variable (ρ : Representation Complex (Matrix.GeneralLinearGroup (Fin (n + 2)) Complex) V)
variable (hρ : TauCeti.IsPolynomialRep ρ)
#check ((TauCeti.IsPolynomialRep.isRationalRep hρ).differential.comp
  (Matrix.reindexLieEquiv (finRotate (n + 2))).toLieHom : MatrixAction n V)
end

#print axioms MolevCapelliScalarAction

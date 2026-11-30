import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.Lie.Classical
import Mathlib.Algebra.Lie.Semisimple.Defs
import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.Eigenspace.Basic

def ReviewedEndpoint : Prop :=
  let L := LieAlgebra.SpecialLinear.sl (Fin 2) Complex
  ∀ (V : Type*) [AddCommGroup V] [Module Complex V]
    [LieRingModule L V] [LieModule Complex L V] [FiniteDimensional Complex V],
    let h : L := LieAlgebra.SpecialLinear.singleSubSingle (0 : Fin 2) 1 (1 : Complex)
    let H := LieModule.toEnd Complex L V h
    (∃ (k : Nat) (S : Fin k → LieSubmodule Complex L V),
      DirectSum.IsInternal (fun i => LieSubmodule.toSubmodule (S i)) ∧
        ∀ i, LieModule.IsIrreducible Complex L (S i)) ∧
    (Nontrivial V → LieModule.IsIrreducible Complex L V →
      ∃ m : Nat,
        Module.finrank Complex V = m + 1 ∧
        (∃ b : Module.Basis (Fin (m + 1)) Complex V,
          ∀ i, H (b i) = ((m : Complex) - 2 * (Fin.val i : Complex)) • b i) ∧
        ∀ i : Fin (m + 1),
          Module.finrank Complex
            (Module.End.eigenspace H ((m : Complex) - 2 * (Fin.val i : Complex))) = 1) ∧
    (Nontrivial V →
      ∃ b : Module.Basis (Fin (Module.finrank Complex V)) Complex V,
        ∀ i, ∃ z : Int, H (b i) = (z : Complex) • b i)

#print LieModule.IsIrreducible
#print LieModule.toEnd
#print LieAlgebra.SpecialLinear.sl
#print LieAlgebra.SpecialLinear.singleSubSingle
#print DirectSum.IsInternal

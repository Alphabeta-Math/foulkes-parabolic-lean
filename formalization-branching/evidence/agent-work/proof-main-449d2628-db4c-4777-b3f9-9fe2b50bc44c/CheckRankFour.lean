import TauCeti.RepresentationTheory.ClassicalGroups.Differential.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Transvection
import TauCeti.RepresentationTheory.ClassicalGroups.Weight.Differential
import TauCeti.RepresentationTheory.ClassicalGroups.Branching.Canonical
import TauCeti.RepresentationTheory.ClassicalGroups.Branching.ContravariantForm
import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.ContravariantForm
import TauCeti.RepresentationTheory.ClassicalGroups.GelfandTsetlin.Basis
import TauCeti.Algebra.Lie.Sl2.Classification
import TauCeti.Algebra.Lie.Sl2.CompleteReducibility
import FoulkesBranching.InitialWeylRootPowerOverlap

theorem RankFourUnitVectorOverlap : (
let γ : Fin 4 → Int := Fin.cons 8 (Fin.cons 2 (Fin.cons 1 (Fin.cons 0 Fin.elim0)))
let c : Fin 2 → Int := Fin.cons 2 (Fin.cons 1 Fin.elim0)
let index : Fin 2 → Int := fun j => Int.ofNat (Fin.val j) + 2
let p : Int := γ 0 - γ 1
let s : Fin 2 → Int := fun j => c j - γ (Fin.succ (Fin.succ j))
let S : Int := Finset.sum Finset.univ s
let k : Int := p - S
let b : Fin 2 → Int := fun j => γ 1 - c j + index j
let a : Fin 2 → Int := fun j => b j + s j
let μ : Fin 4 → Int := Fin.cons (γ 0 - S) (Fin.cons (γ 1) c)
∀ (V : Type*) [AddCommGroup V] [Module Complex V] [Module.Finite Complex V]
  (ρ : Representation Complex (Matrix.GeneralLinearGroup (Fin 4) Complex) V),
  Representation.IsIrreducible ρ →
  ∀ (hpoly : TauCeti.IsPolynomialRep ρ),
  (∃ v : V, v ≠ 0 ∧ v ∈ TauCeti.weightSpace ρ γ ∧
    ∀ (i j : Fin 4) (hij : i < j) (z : Complex),
      ρ (TauCeti.transvectionUnit (ne_of_lt hij) z) v = v) →
  ∀ (form : LinearMap (starRingEnd Complex) V (Module.Dual Complex V)),
  (∀ x y : V, form y x = star (form x y)) →
  (∀ x : V, x ≠ 0 → 0 < Complex.re (form x x)) →
  (∀ (u : Matrix.unitaryGroup (Fin 4) Complex) (x y : V),
    form (ρ (Unitary.toUnits u) x) (ρ (Unitary.toUnits u) y) = form x y) →
  let dE : Fin 4 → Fin 4 → Module.End Complex V :=
    fun i j => TauCeti.IsRationalRep.differential
      (TauCeti.IsPolynomialRep.isRationalRep hpoly) (Matrix.single i j 1)
  (∀ (i j : Fin 4) (x y : V), form (dE i j x) y = form x (dE j i y)) →
  letI : Module Rat (Module.End Complex V) :=
    Module.compHom (Module.End Complex V) (algebraMap Rat Complex)
  let F := dE 1 0
  let E := dE 0 1
  let H := dE 0 0 - dE 1 1
  let gW : Matrix.GeneralLinearGroup (Fin 4) Complex :=
    TauCeti.transvectionWeylElement (show (1 : Fin 4) ≠ 0 from Ne.symm Fin.zero_ne_one)
  let W := ρ gW
  p = 6 ∧ S = 2 ∧ k = 4 ∧ b 0 = 2 ∧ b 1 = 4 ∧
  (∀ j : Fin 2, 2 ≤ index j ∧ index j ≤ b j ∧
    a j = γ 1 - γ (Fin.succ (Fin.succ j)) + index j) ∧
  ((gW : Matrix (Fin 4) (Fin 4) Complex) =
    1 - Matrix.single 0 0 1 - Matrix.single 1 1 1 + Matrix.single 1 0 1 - Matrix.single 0 1 1) ∧
  W = IsNilpotent.exp F * IsNilpotent.exp (-E) * IsNilpotent.exp F ∧
  ∀ (w : V),
    form w w = 1 →
    w ∈ TauCeti.weightSpace ρ μ →
    (∀ i j : Fin 4, i ≠ 0 → i < j → dE i j w = 0) →
    H w = (k : Complex) • w ∧ form (W w) ((F ^ (4 : Nat)) w) = (90 : Complex)
) :=
by
  intro γ c index p s S k b a μ V _ _ _ ρ hirr hpoly htop form hsym hpos hunit dE hadj
    F E H gW W
  -- Xiao's setup on p. 1: the concrete highest weight is dominant and
  -- nonnegative, and the two tail entries interlace the adjacent coordinates.
  have hγ : Antitone γ := by
    rw [Fin.antitone_iff_succ_le]
    intro i
    fin_cases i <;> decide
  have hγnonneg (i : Fin 4) : 0 ≤ γ i := by
    fin_cases i <;> decide
  have hc (j : Fin 2) :
      γ (Fin.castSucc (Fin.succ j)) ≥ c j ∧ c j ≥ γ (Fin.succ (Fin.succ j)) := by
    fin_cases j <;> decide
  have hp : p = 6 := rfl
  have hS : S = 2 := by
    change Finset.sum Finset.univ s = 2
    rw [Fin.sum_univ_two]
    rfl
  have hk : k = 4 := by
    change p - S = 4
    rw [hp, hS]
    decide
  have hk₀ : 0 ≤ k := by
    rw [hk]
    decide
  have hb₀ : b 0 = 2 := rfl
  have hb₁ : b 1 = 4 := rfl
  -- InitialWeylRootPowerOverlap packages Xiao's Steps (1)–(6).
  -- Specialize the calculation at rank four with the same representation,
  -- Hermitian form and adjoint action.
  obtain ⟨hgW, hW, htail, hoverlap⟩ :=
    InitialWeylRootPowerOverlap 2 γ hγ hγnonneg V ρ hirr hpoly htop
      form hsym hpos hunit hadj c hc hk₀
  refine ⟨hp, hS, hk, hb₀, hb₁, ?_, hgW, hW, ?_⟩
  · intro j
    exact ⟨(htail j).1, (htail j).2.1, (htail j).2.2.1⟩
  · intro w hwnorm hwweight hwhigh
    obtain ⟨hHw, hpair, _⟩ := hoverlap w hwnorm hwweight hwhigh
    refine ⟨hHw, ?_⟩
    -- Page 4 regression in (6): both rising factorials have length one.
    -- Keep the finite product explicit until splitting it into its two factors.
    dsimp only at hpair
    rw [Fin.prod_univ_two] at hpair
    have hpower :
        Int.toNat (γ 0 - γ 1 - Finset.sum Finset.univ
          (fun j : Fin 2 => c j - γ (Fin.succ (Fin.succ j)))) = 4 :=
      congrArg Int.toNat hk
    rw [hpower] at hpair
    dsimp only [W, gW, F, dE]
    -- Matching the rank-specialized differential needs a local recursion bound.
    set_option maxRecDepth 1200 in
    refine hpair.trans ?_
    change (-1 : Complex) ^ (2 : Nat) * ((720 : Nat) : Complex) /
      (((2 : Nat) : Complex) * ((4 : Nat) : Complex)) = 90
    norm_num

#print axioms RankFourUnitVectorOverlap

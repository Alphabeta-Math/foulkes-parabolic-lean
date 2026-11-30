import FoulkesBranching.RisingFactorial
import FoulkesBranching.VandermondeIdentity
import FoulkesBranching.FiniteDimensionalSlTwoRepresentations
import FoulkesBranching.InitialLeviHighestLine
import FoulkesBranching.RootPowerBranchingNonvanishing
import FoulkesBranching.AdmissibleBranchingOverlapNonvanishing
import FoulkesBranching.BranchingRaisingCoefficient
import FoulkesBranching.BranchingSquaredNorm
import FoulkesBranching.BranchingStepNormRatio
import FoulkesBranching.RootStringNormMoments
import FoulkesBranching.SuTwoMomentIdentity
import FoulkesBranching.IrreducibleSuTwoMomentsAndOverlap
import FoulkesBranching.IrreducibleSuTwoMomentPolynomial
import FoulkesBranching.BranchingMomentDerivative
import FoulkesBranching.RisingFactorialRatioPolynomial
import FoulkesBranching.PolynomialFiniteDifferenceIdentity
import FoulkesBranching.InitialWeylRootPowerOverlap
import FoulkesBranching.RootPowerLeviHighestVectors
import FoulkesBranching.WeylRootPowerOverlapTransfer
import FoulkesBranching.AdmissibleBranchParameters
import FoulkesBranching.RankFourUnitVectorOverlap
import FoulkesBranching.MolevNormalizedLowererHighestness
import FoulkesBranching.MolevCapelliScalarAction
import FoulkesBranching.MolevCapelliRaiseLowerEvaluation

set_option maxHeartbeats 2000000
attribute [local instance 100] LieRing.ofAssociativeRing

theorem FinalReviewed_RisingFactorial :
    (_root_.RisingFactorial : (
∀ (R : Type*) [Semiring R], Nat → Polynomial R
)) =
      (@ascPochhammer) := by
  rfl
#print axioms FinalReviewed_RisingFactorial

theorem FinalReviewed_VandermondeIdentity : (
∀ (m n k : Nat), Nat.choose (m + n) k = Finset.sum (Finset.range (k + 1)) (fun i => Nat.choose m i * Nat.choose n (k - i))
) := by
  exact _root_.VandermondeIdentity
#print axioms FinalReviewed_VandermondeIdentity

theorem FinalReviewed_FiniteDimensionalSlTwoRepresentations : (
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
) := by
  exact _root_.FiniteDimensionalSlTwoRepresentations
#print axioms FinalReviewed_FiniteDimensionalSlTwoRepresentations

theorem FinalReviewed_InitialLeviHighestLine : (
∀ (n : Nat) (γ : Fin (n + 2) → Int),
  Antitone γ →
  (∀ i : Fin (n + 2), 0 ≤ γ i) →
  ∀ (V : Type*) [AddCommGroup V] [Module Complex V] [Module.Finite Complex V]
    (ρ : Representation Complex (Matrix.GeneralLinearGroup (Fin (n + 2)) Complex) V),
  Representation.IsIrreducible ρ →
  ∀ (hpoly : TauCeti.IsPolynomialRep ρ),
  (∃ v : V, v ≠ 0 ∧ v ∈ TauCeti.weightSpace ρ γ ∧
    ∀ (i j : Fin (n + 2)) (hij : i < j) (z : Complex),
      ρ (TauCeti.transvectionUnit (ne_of_lt hij) z) v = v) →
  ∀ (B : V →ₛₗ[starRingEnd Complex] V →ₗ[Complex] Complex),
  (∀ x y : V, B y x = star (B x y)) →
  (∀ x : V, x ≠ 0 → 0 < Complex.re (B x x)) →
  (∀ (u : Matrix.unitaryGroup (Fin (n + 2)) Complex) (x y : V),
    B (ρ (Unitary.toUnits u) x) (ρ (Unitary.toUnits u) y) = B x y) →
  let dE : Fin (n + 2) → Fin (n + 2) → Module.End Complex V :=
    fun i j => TauCeti.IsRationalRep.differential
      (TauCeti.IsPolynomialRep.isRationalRep hpoly) (Matrix.single i j 1)
  (∀ (i j : Fin (n + 2)) (x y : V), B (dE i j x) y = B x (dE j i y)) →
  letI : Module Rat (Module.End Complex V) :=
    Module.compHom (Module.End Complex V) (algebraMap Rat Complex)
  let F := dE 1 0
  let E := dE 0 1
  let H := dE 0 0 - dE 1 1
  let gW : Matrix.GeneralLinearGroup (Fin (n + 2)) Complex :=
    TauCeti.transvectionWeylElement (show (1 : Fin (n + 2)) ≠ 0 from Ne.symm Fin.zero_ne_one)
  let W := ρ gW
  ∀ (c : Fin n → Int),
  (∀ j : Fin n, γ (Fin.castSucc (Fin.succ j)) ≥ c j ∧ c j ≥ γ (Fin.succ (Fin.succ j))) →
  let p := γ 0 - γ 1
  let s : Fin n → Int := fun j => c j - γ (Fin.succ (Fin.succ j))
  let S := Finset.sum Finset.univ s
  let k := p - S
  let b : Fin n → Int := fun j => γ 1 - c j + ((j.val : Int) + 2)
  let a : Fin n → Int := fun j => b j + s j
  0 ≤ k →
  let μ : Fin (n + 2) → Int := Fin.cons (γ 0 - S) (Fin.cons (γ 1) c)
  ((gW : Matrix (Fin (n + 2)) (Fin (n + 2)) Complex) =
    1 - Matrix.single 0 0 1 - Matrix.single 1 1 1 + Matrix.single 1 0 1 - Matrix.single 0 1 1) ∧
  W = IsNilpotent.exp F * IsNilpotent.exp (-E) * IsNilpotent.exp F ∧
  (∀ j : Fin n,
    2 ≤ (j.val : Int) + 2 ∧ (j.val : Int) + 2 ≤ b j ∧
      a j = γ 1 - γ (Fin.succ (Fin.succ j)) + ((j.val : Int) + 2)) ∧
  ∃! L : Submodule Complex V,
    Module.finrank Complex L = 1 ∧
    (∀ v : V, v ∈ L ↔ v ∈ TauCeti.weightSpace ρ μ ∧
      ∀ i j : Fin (n + 2), i ≠ 0 → i < j → dE i j v = 0) ∧
    (∃ w : V, w ∈ L ∧ B w w = 1) ∧
    (∀ v : V, v ∈ L → H v = (k : Complex) • v)
) := by
  exact _root_.InitialLeviHighestLine
#print axioms FinalReviewed_InitialLeviHighestLine

theorem FinalReviewed_RootPowerBranchingNonvanishing : (
∀ (n : Nat) (γ : Fin (n + 2) → Int),
  Antitone γ →
  (∀ i : Fin (n + 2), 0 ≤ γ i) →
  ∀ (V : Type*) [AddCommGroup V] [Module Complex V] [Module.Finite Complex V]
    (ρ : Representation Complex (Matrix.GeneralLinearGroup (Fin (n + 2)) Complex) V),
  Representation.IsIrreducible ρ →
  ∀ (hpoly : TauCeti.IsPolynomialRep ρ),
  (∃ v : V, v ≠ 0 ∧ v ∈ TauCeti.weightSpace ρ γ ∧
    ∀ (i j : Fin (n + 2)) (hij : i < j) (z : Complex),
      ρ (TauCeti.transvectionUnit (ne_of_lt hij) z) v = v) →
  ∀ (form : LinearMap (starRingEnd Complex) V (Module.Dual Complex V)),
  (∀ x y : V, form y x = star (form x y)) →
  (∀ x : V, x ≠ 0 → 0 < Complex.re (form x x)) →
  (∀ (u : Matrix.unitaryGroup (Fin (n + 2)) Complex) (x y : V),
    form (ρ (Unitary.toUnits u) x) (ρ (Unitary.toUnits u) y) = form x y) →
  let dE : Fin (n + 2) → Fin (n + 2) → Module.End Complex V :=
    fun i j => TauCeti.IsRationalRep.differential
      (TauCeti.IsPolynomialRep.isRationalRep hpoly) (Matrix.single i j 1)
  (∀ (i j : Fin (n + 2)) (x y : V), form (dE i j x) y = form x (dE j i y)) →
  let F := dE 1 0
  let E := dE 0 1
  let H := dE 0 0 - dE 1 1
  let gW : Matrix.GeneralLinearGroup (Fin (n + 2)) Complex :=
    TauCeti.transvectionWeylElement (show (1 : Fin (n + 2)) ≠ 0 from Ne.symm Fin.zero_ne_one)
  let W := ρ gW
  letI : Module Rat (Module.End Complex V) :=
    Module.compHom (Module.End Complex V) (algebraMap Rat Complex)
  ∀ (c : Fin n → Int),
  (∀ j : Fin n, γ (Fin.castSucc (Fin.succ j)) ≥ c j ∧
    c j ≥ γ (Fin.succ (Fin.succ j))) →
  let index : Fin n → Int := fun j => Int.ofNat j.val + 2
  let p : Int := γ 0 - γ 1
  let s : Fin n → Int := fun j => c j - γ (Fin.succ (Fin.succ j))
  let S : Int := Finset.sum Finset.univ s
  let k : Int := p - S
  let bTail : Fin n → Int := fun j => γ 1 - c j + index j
  let aTail : Fin n → Int := fun j => bTail j + s j
  0 ≤ k →
  let μ : Fin (n + 2) → Int := Fin.cons (γ 0 - S) (Fin.cons (γ 1) c)
  let isInitial : V → Prop := fun w =>
    w ∈ TauCeti.weightSpace ρ μ ∧
      ∀ i j : Fin (n + 2), i ≠ 0 → i < j → dE i j w = 0
  let denom : Complex := Finset.prod Finset.univ (fun j : Fin n =>
    (Nat.ascFactorial (Int.toNat (bTail j)) (Int.toNat (s j)) : Complex))
  let leviWeight : Int → Fin (n + 1) → Int := fun A => Fin.cons A c
  let isLeviHighest : Fin (n + 2) → Int → V → Prop := fun omitted A v =>
    (∀ i : Fin (n + 1),
      dE (Fin.succAbove omitted i) (Fin.succAbove omitted i) v =
        (Int.cast (leviWeight A i) : Complex) • v) ∧
    (∀ i j : Fin (n + 1), i < j → dE (Fin.succAbove omitted i) (Fin.succAbove omitted j) v = 0)
  let omittedWeight : Int → Int := fun A => γ 0 - S - (A - γ 1)
  let sourceWeight : Int → Fin (n + 2) → Int :=
    fun B => Fin.cons (omittedWeight B) (leviWeight B)
  let targetWeight : Int → Fin (n + 2) → Int :=
    fun D => Fin.cons D (Fin.cons (omittedWeight D) c)
  let rootWeight : Fin (n + 2) → Int := Fin.cons (-1) (Fin.cons 1 (fun _ : Fin n => 0))
  ((gW : Matrix (Fin (n + 2)) (Fin (n + 2)) Complex) =
    1 - Matrix.single 0 0 1 - Matrix.single 1 1 1 + Matrix.single 1 0 1 - Matrix.single 0 1 1) ∧
  W = IsNilpotent.exp F * IsNilpotent.exp (-E) * IsNilpotent.exp F ∧
  (∀ j : Fin n, 2 ≤ index j ∧ index j ≤ bTail j ∧
    aTail j = γ 1 - γ (Fin.succ (Fin.succ j)) + index j) ∧
  (∃! L : Submodule Complex V,
    Module.finrank Complex L = 1 ∧
    (∀ v : V, v ∈ L ↔ isInitial v) ∧
    (∃ w : V, w ∈ L ∧ form w w = 1)) ∧
  (∀ (w : V), form w w = 1 → isInitial w →
    H w = (k : Complex) • w ∧
    ∀ (b d : Nat), Int.ofNat b + Int.ofNat d ≤ k →
      let h : Int := k - Int.ofNat b - Int.ofNat d
      let v_b := (F ^ b) w
      let z_d := W ((F ^ d) w)
      let μ_b : Fin (n + 2) → Int :=
        Fin.cons (γ 0 - S - Int.ofNat b) (Fin.cons (γ 1 + Int.ofNat b) c)
      let ν_d : Fin (n + 2) → Int :=
        Fin.cons (γ 1 + Int.ofNat d) (Fin.cons (γ 0 - S - Int.ofNat d) c)
      (v_b ≠ 0 ∧ v_b ∈ TauCeti.weightSpace ρ μ_b ∧
        ∀ i j : Fin (n + 2), i ≠ 0 → i < j → dE i j v_b = 0) ∧
      (z_d ≠ 0 ∧ z_d ∈ TauCeti.weightSpace ρ ν_d ∧
        ∀ i j : Fin (n + 2), i ≠ 1 → j ≠ 1 → i < j → dE i j z_d = 0) ∧
      let overlap := form z_d ((F ^ Int.toNat h) v_b)
      overlap = (-1 : Complex) ^ (Int.toNat S + d) *
        (Nat.factorial (Int.toNat p) : Complex) / denom ∧ overlap ≠ 0) ∧
  ∀ (B D : Int) (h : Nat) (v z : V),
    v ≠ 0 → z ≠ 0 → isLeviHighest 0 B v → isLeviHighest 1 D z →
    (∀ i : Fin (n + 2), targetWeight D i = sourceWeight B i + Int.ofNat h * rootWeight i) →
    form z ((F ^ h) v) ≠ 0
) := by
  exact _root_.RootPowerBranchingNonvanishing
#print axioms FinalReviewed_RootPowerBranchingNonvanishing

theorem FinalReviewed_AdmissibleBranchingOverlapNonvanishing : (
∀ (n : Nat) (γ : Fin (n + 2) → Int),
  Antitone γ →
  (∀ i : Fin (n + 2), 0 ≤ γ i) →
  ∀ (V : Type*) [AddCommGroup V] [Module Complex V] [Module.Finite Complex V]
    (ρ : Representation Complex (Matrix.GeneralLinearGroup (Fin (n + 2)) Complex) V),
  Representation.IsIrreducible ρ →
  ∀ (hpoly : TauCeti.IsPolynomialRep ρ),
  (∃ v : V, v ≠ 0 ∧ v ∈ TauCeti.weightSpace ρ γ ∧
    ∀ (i j : Fin (n + 2)) (hij : i < j) (z : Complex),
      ρ (TauCeti.transvectionUnit (ne_of_lt hij) z) v = v) →
  ∀ (form : LinearMap (starRingEnd Complex) V (Module.Dual Complex V)),
  (∀ x y : V, form y x = star (form x y)) →
  (∀ x : V, x ≠ 0 → 0 < Complex.re (form x x)) →
  (∀ (u : Matrix.unitaryGroup (Fin (n + 2)) Complex) (x y : V),
    form (ρ (Unitary.toUnits u) x) (ρ (Unitary.toUnits u) y) = form x y) →
  let dE : Fin (n + 2) → Fin (n + 2) → Module.End Complex V :=
    fun i j => TauCeti.IsRationalRep.differential
      (TauCeti.IsPolynomialRep.isRationalRep hpoly) (Matrix.single i j 1)
  (∀ (i j : Fin (n + 2)) (x y : V), form (dE i j x) y = form x (dE j i y)) →
  let F := dE 1 0
  let E := dE 0 1
  let _H := dE 0 0 - dE 1 1
  let gW : Matrix.GeneralLinearGroup (Fin (n + 2)) Complex :=
    TauCeti.transvectionWeylElement (show (1 : Fin (n + 2)) ≠ 0 from Ne.symm Fin.zero_ne_one)
  let W := ρ gW
  letI : Module Rat (Module.End Complex V) :=
    Module.compHom (Module.End Complex V) (algebraMap Rat Complex)
  ∀ (c : Fin n → Int),
  (∀ j : Fin n, γ (Fin.castSucc (Fin.succ j)) ≥ c j ∧
    c j ≥ γ (Fin.succ (Fin.succ j))) →
  let index : Fin n → Int := fun j => Int.ofNat j.val + 2
  let p : Int := γ 0 - γ 1
  let s : Fin n → Int := fun j => c j - γ (Fin.succ (Fin.succ j))
  let S : Int := Finset.sum Finset.univ s
  let k : Int := p - S
  let bTail : Fin n → Int := fun j => γ 1 - c j + index j
  let aTail : Fin n → Int := fun j => bTail j + s j
  0 ≤ k →
  let leviWeight : Int → Fin (n + 1) → Int := fun A => Fin.cons A c
  let isLeviHighest : Fin (n + 2) → Int → V → Prop := fun omitted A v =>
    (∀ i : Fin (n + 1),
      dE (Fin.succAbove omitted i) (Fin.succAbove omitted i) v =
        (Int.cast (leviWeight A i) : Complex) • v) ∧
    (∀ i j : Fin (n + 1), i < j →
      dE (Fin.succAbove omitted i) (Fin.succAbove omitted j) v = 0)
  let occurs : Fin (n + 2) → Int → Prop :=
    fun omitted A => ∃ v : V, v ≠ 0 ∧ isLeviHighest omitted A v
  let omittedWeight : Int → Int := fun A => γ 0 - S - (A - γ 1)
  let sourceWeight : Int → Fin (n + 2) → Int :=
    fun B => Fin.cons (omittedWeight B) (leviWeight B)
  let targetWeight : Int → Fin (n + 2) → Int :=
    fun D => Fin.cons D (Fin.cons (omittedWeight D) c)
  let rootWeight : Fin (n + 2) → Int := Fin.cons (-1) (Fin.cons 1 (fun _ : Fin n => 0))
  let weightShift : Int → Int → Int → Prop := fun B D h =>
    ∀ i : Fin (n + 2), targetWeight D i = sourceWeight B i + h * rootWeight i
  ((gW : Matrix (Fin (n + 2)) (Fin (n + 2)) Complex) =
    1 - Matrix.single 0 0 1 - Matrix.single 1 1 1 + Matrix.single 1 0 1 - Matrix.single 0 1 1) ∧
  W = IsNilpotent.exp F * IsNilpotent.exp (-E) * IsNilpotent.exp F ∧
  (∀ j : Fin n, 2 ≤ index j ∧ index j ≤ bTail j ∧
    aTail j = γ 1 - γ (Fin.succ (Fin.succ j)) + index j) ∧
  (∀ (B D h : Int),
    let b : Int := B - γ 1
    let d : Int := D - γ 1
    (occurs 0 B ∧ occurs 1 D ∧ 0 ≤ h ∧ weightShift B D h) ↔
      (0 ≤ b ∧ 0 ≤ d ∧ b + d ≤ k ∧ h = p - S - b - d)) ∧
  ∀ (B D h : Int) (v z : V),
    v ≠ 0 → z ≠ 0 →
    isLeviHighest 0 B v → isLeviHighest 1 D z →
    0 ≤ h → weightShift B D h →
    form z ((F ^ Int.toNat h) v) ≠ 0
) := by
  exact _root_.AdmissibleBranchingOverlapNonvanishing
#print axioms FinalReviewed_AdmissibleBranchingOverlapNonvanishing

theorem FinalReviewed_BranchingRaisingCoefficient : (
∀ (n : Nat) (V : Type*) [AddCommGroup V] [Module Complex V]
  (ρ : Representation Complex (Matrix.GeneralLinearGroup (Fin (n + 2)) Complex) V)
  (hPolynomial : TauCeti.IsPolynomialRep ρ),
  Representation.IsIrreducible ρ →
  ∀ (γ : Fin (n + 2) → Int) (c : Fin n → Int),
    Antitone γ →
    (∀ i, 0 ≤ γ i) →
    (∀ j : Fin n, γ (Fin.castSucc (Fin.succ j)) ≥ c j ∧
      c j ≥ γ (Fin.succ (Fin.succ j))) →
    let p : Int := γ 0 - γ 1
    let s : Fin n → Int := fun j => c j - γ (Fin.succ (Fin.succ j))
    let S : Int := Finset.sum Finset.univ s
    let k : Int := p - S
    let b : Fin n → Int := fun j =>
      γ 1 - c j + Int.ofNat (Fin.val (Fin.succ (Fin.succ j)))
    let _a : Fin n → Int := fun j => b j + s j
    0 ≤ k →
    let X : Fin (n + 2) → Fin (n + 2) → Module.End Complex V := fun i j =>
      TauCeti.IsRationalRep.differential
        (TauCeti.IsPolynomialRep.isRationalRep hPolynomial) (Matrix.single i j 1)
    let F := X 1 0
    let _E := X 0 1
    let _H := X 0 0 - X 1 1
    let _W := ρ (TauCeti.transvectionWeylElement (A := Complex)
      (show (1 : Fin (n + 2)) ≠ 0 from Fin.succ_ne_zero (0 : Fin (n + 1))))
    ∀ (form : LinearMap (starRingEnd Complex) V (Module.Dual Complex V)),
      (∀ x y : V, star (form y x) = form x y) →
      (∀ x : V, x ≠ 0 → 0 < Complex.re (form x x)) →
      (∀ (u : Matrix.unitaryGroup (Fin (n + 2)) Complex) (x y : V),
        form (ρ (Unitary.toUnits u) x) (ρ (Unitary.toUnits u) y) = form x y) →
      (∀ (i j : Fin (n + 2)) (x y : V), form (X i j x) y = form x (X j i y)) →
      let axis : Fin (n + 2) → Fin (n + 2) := Fin.lastCases 0 Fin.succ
      ∀ (top : V), top ≠ 0 →
        (∀ i : Fin (n + 2), X (axis i) (axis i) top = (γ i : Complex) • top) →
        (∀ i j : Fin (n + 2), i < j → X (axis i) (axis j) top = 0) →
        let μ : Int → Fin (n + 1) → Int := fun B => Fin.cases B c
        let shiftedDiagonal : Fin (n + 1) → Module.End Complex V := fun i =>
          X (Fin.succ i) (Fin.succ i) - (Fin.val i : Complex) • 1
        let lowering : Fin (n + 1) → Module.End Complex V := fun i =>
          Finset.sum (Finset.powerset (Finset.Ioi i)) fun intermediates =>
            let path := Finset.sort intermediates
            let complement := Finset.sort (Finset.Ioi i \ intermediates)
            let rows := List.map Fin.succ path ++ [0]
            let columns := List.map Fin.succ (i :: path)
            List.prod (List.zipWith X rows columns) *
              List.prod (List.map (fun j => shiftedDiagonal i - shiftedDiagonal j) complement)
        let ξ : Int → V := fun B =>
          (List.prod (List.ofFn fun i : Fin (n + 1) =>
            lowering i ^ Int.toNat (γ (Fin.castSucc i) - μ B i))) top
        let A : Int → Int := fun B => (γ 0 - B) *
          Finset.prod (Finset.univ : Finset (Fin (n + 1))) (fun i =>
            B - γ (Fin.succ i) + Int.ofNat (Fin.val (Fin.succ i)))
        (∀ j : Fin n, Int.ofNat (Fin.val (Fin.succ (Fin.succ j))) ≤ b j) ∧
        (∀ B : Int, γ 1 ≤ B → B ≤ γ 0 →
          ξ B ≠ 0 ∧
          (∀ i : Fin (n + 1), X (Fin.succ i) (Fin.succ i) (ξ B) = (μ B i : Complex) • ξ B) ∧
          (∀ i j : Fin (n + 1), i < j → X (Fin.succ i) (Fin.succ j) (ξ B) = 0) ∧
          (B < γ 0 → F (ξ B) = (A B : Complex) • ξ (B + 1))) ∧
        F (ξ (γ 0)) = 0 ∧
        (∀ i j : Fin (n + 1), i < j → Commute (X (Fin.succ i) (Fin.succ j)) F)
) := by
  exact _root_.BranchingRaisingCoefficient
#print axioms FinalReviewed_BranchingRaisingCoefficient

theorem FinalReviewed_BranchingSquaredNorm : (
∀ (n : Nat) (γ : Fin (n + 2) → Int)
  (_ : Antitone γ) (_ : ∀ i, 0 ≤ γ i)
  (c : Fin n → Int)
  (_ : ∀ j : Fin n,
    γ (Fin.succ (Fin.succ j)) ≤ c j ∧ c j ≤ γ (Fin.castSucc (Fin.succ j))),
  let axis₀ : Fin (n + 2) := 0
  let axis₁ : Fin (n + 2) := ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ n)⟩
  let p : Int := γ axis₀ - γ axis₁
  let s : Fin n → Int := fun j => c j - γ (Fin.succ (Fin.succ j))
  let S : Int := Finset.sum Finset.univ s
  let k : Int := p - S
  let _b : Fin n → Int := fun j => γ axis₁ - c j + (Int.ofNat j.val + 2)
  let _a : Fin n → Int := fun j => _b j + s j
  ∀ (_ : 0 ≤ k) (V : Type*) [AddCommGroup V] [Module Complex V] [Module.Finite Complex V]
    (ρ : Representation Complex (Matrix.GeneralLinearGroup (Fin (n + 2)) Complex) V)
    (hρ : TauCeti.IsPolynomialRep ρ) (_ : Representation.IsIrreducible ρ)
    (form : V →ₛₗ[starRingEnd Complex] V →ₗ[Complex] Complex)
    (_ : LinearMap.IsSymm form)
    (_ : ∀ x : V, x ≠ 0 → 0 < Complex.re (form x x))
    (_ : ∀ g : Matrix.GeneralLinearGroup (Fin (n + 2)) Complex,
      Matrix.conjTranspose (g : Matrix (Fin (n + 2)) (Fin (n + 2)) Complex) *
        (g : Matrix (Fin (n + 2)) (Fin (n + 2)) Complex) = 1 →
      ∀ x y : V, form (ρ g x) (ρ g y) = form x y),
    let D := TauCeti.IsRationalRep.differential (TauCeti.IsPolynomialRep.isRationalRep hρ)
    let unit : Fin (n + 2) → Fin (n + 2) → Module.End Complex V :=
      fun i j => D (Matrix.single i j 1)
    let _F := unit axis₁ axis₀
    let _E := unit axis₀ axis₁
    let _H := unit axis₀ axis₀ - unit axis₁ axis₁
    let _W := ρ (TauCeti.transvectionWeylElement
      (show axis₁ ≠ axis₀ from fun h => Nat.one_ne_zero (congrArg Fin.val h)))
    let relabel : Fin (n + 2) → Fin (n + 2) := fun i => i + axis₁
    let e : Fin (n + 2) → Fin (n + 2) → Module.End Complex V :=
      fun i j => unit (relabel i) (relabel j)
    ∀ (_ : ∀ (i j : Fin (n + 2)) (x y : V), form (unit i j x) y = form x (unit j i y))
      (ξ : V) (_ : ξ ≠ 0)
      (_ : ∀ i : Fin (n + 2), e i i ξ = (Int.cast (γ i) : Complex) • ξ)
      (_ : ∀ i j : Fin (n + 2), i < j → e i j ξ = 0),
      let last : Fin (n + 2) := Fin.last (n + 1)
      let h : Fin (n + 1) → Module.End Complex V :=
        fun i => e (Fin.castSucc i) (Fin.castSucc i) - (Nat.cast i.val : Complex) • 1
      let lowering : Fin (n + 1) → Module.End Complex V := fun i =>
        let greater := Finset.filter (fun j : Fin (n + 1) => i < j) Finset.univ
        Finset.sum (Finset.powerset greater) (fun chain =>
          let middle := List.map Fin.castSucc (Finset.sort chain (· ≤ ·))
          let rootProduct := List.prod
            (List.zipWith e (middle ++ [last]) (Fin.castSucc i :: middle))
          let cartanProduct := List.prod
            (List.map (fun j => h i - h j) (Finset.sort (greater \ chain) (· ≤ ·)))
          rootProduct * cartanProduct)
      let μ : Int → Fin (n + 1) → Int := fun B => Fin.cons B c
      let ξB : Int → V := fun B =>
        List.foldr
          (fun (i : Fin (n + 1)) v =>
            (lowering i ^ Int.toNat (γ (Fin.castSucc i) - μ B i)) v)
          ξ (List.finRange (n + 1))
      ∃ K : Real, 0 < K ∧ ∀ B : Int, γ axis₁ ≤ B → B ≤ γ axis₀ →
        ξB B ≠ 0 ∧
        (∀ i : Fin (n + 1),
          e (Fin.castSucc i) (Fin.castSucc i) (ξB B) = (Int.cast (μ B i) : Complex) • ξB B) ∧
        (∀ i j : Fin (n + 1), i < j → e (Fin.castSucc i) (Fin.castSucc j) (ξB B) = 0) ∧
        Complex.re (form (ξB B) (ξB B)) =
          K * (Nat.factorial (Int.toNat (γ axis₀ - B)) : Real) /
            (Finset.prod (Finset.univ : Finset (Fin (n + 1))) (fun i =>
              (Nat.factorial (Int.toNat (B - γ (Fin.succ i) + Int.ofNat i.val)) : Real)) *
             Finset.prod (Finset.univ : Finset (Fin n)) (fun j =>
              (Nat.factorial (Int.toNat (B - c j + Int.ofNat j.val + 1)) : Real)))
) := by
  exact _root_.BranchingSquaredNorm
#print axioms FinalReviewed_BranchingSquaredNorm

theorem FinalReviewed_BranchingStepNormRatio : (
∀ (n : Nat) (V : Type*) [AddCommGroup V] [Module Complex V] [Module.Finite Complex V]
  (ρ : Representation Complex (Matrix.GeneralLinearGroup (Fin (n + 2)) Complex) V)
  (hPolynomial : TauCeti.IsPolynomialRep ρ),
  Representation.IsIrreducible ρ →
  ∀ (γ : Fin (n + 2) → Int) (c : Fin n → Int),
    Antitone γ →
    (∀ i, 0 ≤ γ i) →
    (∀ j : Fin n, γ (Fin.castSucc (Fin.succ j)) ≥ c j ∧
      c j ≥ γ (Fin.succ (Fin.succ j))) →
    let p : Int := γ 0 - γ 1
    let s : Fin n → Int := fun j => c j - γ (Fin.succ (Fin.succ j))
    let S : Int := Finset.sum Finset.univ s
    let k : Int := p - S
    let b : Fin n → Int := fun j =>
      γ 1 - c j + Int.ofNat (Fin.val (Fin.succ (Fin.succ j)))
    let _a : Fin n → Int := fun j => b j + s j
    0 ≤ k →
    let X : Fin (n + 2) → Fin (n + 2) → Module.End Complex V := fun i j =>
      TauCeti.IsRationalRep.differential
        (TauCeti.IsPolynomialRep.isRationalRep hPolynomial) (Matrix.single i j 1)
    let F := X 1 0
    let _E := X 0 1
    let _H := X 0 0 - X 1 1
    let _W := ρ (TauCeti.transvectionWeylElement (A := Complex)
      (show (1 : Fin (n + 2)) ≠ 0 from Fin.succ_ne_zero (0 : Fin (n + 1))))
    ∀ (form : LinearMap (starRingEnd Complex) V (Module.Dual Complex V)),
      (∀ x y : V, star (form y x) = form x y) →
      (∀ x : V, x ≠ 0 → 0 < Complex.re (form x x)) →
      (∀ (u : Matrix.unitaryGroup (Fin (n + 2)) Complex) (x y : V),
        form (ρ (Unitary.toUnits u) x) (ρ (Unitary.toUnits u) y) = form x y) →
      (∀ (i j : Fin (n + 2)) (x y : V), form (X i j x) y = form x (X j i y)) →
      let axis : Fin (n + 2) → Fin (n + 2) := Fin.lastCases 0 Fin.succ
      ∀ (top : V), top ≠ 0 →
        (∀ i : Fin (n + 2), X (axis i) (axis i) top = (γ i : Complex) • top) →
        (∀ i j : Fin (n + 2), i < j → X (axis i) (axis j) top = 0) →
        let μ : Int → Fin (n + 1) → Int := fun B => Fin.cases B c
        let shiftedDiagonal : Fin (n + 1) → Module.End Complex V := fun i =>
          X (Fin.succ i) (Fin.succ i) - (Fin.val i : Complex) • 1
        let lowering : Fin (n + 1) → Module.End Complex V := fun i =>
          Finset.sum (Finset.powerset (Finset.Ioi i)) fun intermediates =>
            let path := Finset.sort intermediates
            let complement := Finset.sort (Finset.Ioi i \ intermediates)
            let rows := List.map Fin.succ path ++ [0]
            let columns := List.map Fin.succ (i :: path)
            List.prod (List.zipWith X rows columns) *
              List.prod (List.map (fun j => shiftedDiagonal i - shiftedDiagonal j) complement)
        let ξ : Int → V := fun B =>
          (List.prod (List.ofFn fun i : Fin (n + 1) =>
            lowering i ^ Int.toNat (γ (Fin.castSucc i) - μ B i))) top
        let A : Int → Int := fun B => (γ 0 - B) *
          Finset.prod (Finset.univ : Finset (Fin (n + 1))) (fun i =>
            B - γ (Fin.succ i) + Int.ofNat (Fin.val (Fin.succ i)))
        let tailProduct : Int → Real := fun B =>
          Finset.prod (Finset.univ : Finset (Fin n)) (fun j =>
            ((B - c j + Int.ofNat (Fin.val (Fin.succ (Fin.succ j))) : Int) : Real))
        let normSq : V → Real := fun v => Complex.re (form v v)
        let N : Int → Real := fun B => normSq (ξ B)
        ∀ B : Int, γ 1 ≤ B → B < γ 0 →
          N (B + 1) / N B = 1 / ((A B : Real) * tailProduct B) ∧
          normSq (F (ξ B)) / N B = (A B : Real) / tailProduct B
) := by
  exact _root_.BranchingStepNormRatio
#print axioms FinalReviewed_BranchingStepNormRatio

theorem FinalReviewed_RootStringNormMoments : (
∀ (n : Nat) (γ : Fin (n + 2) → Int),
  Antitone γ →
  (∀ i : Fin (n + 2), 0 ≤ γ i) →
  ∀ (V : Type*) [AddCommGroup V] [Module Complex V] [Module.Finite Complex V]
    (ρ : Representation Complex (Matrix.GeneralLinearGroup (Fin (n + 2)) Complex) V),
  Representation.IsIrreducible ρ →
  ∀ (hpoly : TauCeti.IsPolynomialRep ρ),
  (∃ v : V, v ≠ 0 ∧ v ∈ TauCeti.weightSpace ρ γ ∧
    ∀ (i j : Fin (n + 2)) (hij : i < j) (z : Complex),
      ρ (TauCeti.transvectionUnit (ne_of_lt hij) z) v = v) →
  ∀ (form : LinearMap (starRingEnd Complex) V (Module.Dual Complex V)),
  (∀ x y : V, form y x = star (form x y)) →
  (∀ x : V, x ≠ 0 → 0 < Complex.re (form x x)) →
  (∀ (u : Matrix.unitaryGroup (Fin (n + 2)) Complex) (x y : V),
    form (ρ (Unitary.toUnits u) x) (ρ (Unitary.toUnits u) y) = form x y) →
  let dE : Fin (n + 2) → Fin (n + 2) → Module.End Complex V :=
    fun i j => TauCeti.IsRationalRep.differential
      (TauCeti.IsPolynomialRep.isRationalRep hpoly) (Matrix.single i j 1)
  (∀ (i j : Fin (n + 2)) (x y : V), form (dE i j x) y = form x (dE j i y)) →
  letI : Module Rat (Module.End Complex V) :=
    Module.compHom (Module.End Complex V) (algebraMap Rat Complex)
  let F := dE 1 0
  let E := dE 0 1
  let H := dE 0 0 - dE 1 1
  let gW : Matrix.GeneralLinearGroup (Fin (n + 2)) Complex :=
    TauCeti.transvectionWeylElement (show (1 : Fin (n + 2)) ≠ 0 from Ne.symm Fin.zero_ne_one)
  let W := ρ gW
  ∀ (c : Fin n → Int),
  (∀ j : Fin n, γ (Fin.castSucc (Fin.succ j)) ≥ c j ∧ c j ≥ γ (Fin.succ (Fin.succ j))) →
  let p : Int := γ 0 - γ 1
  let s : Fin n → Int := fun j => c j - γ (Fin.succ (Fin.succ j))
  let S : Int := Finset.sum Finset.univ s
  let k : Int := p - S
  let b : Fin n → Int := fun j => γ 1 - c j + (Int.ofNat j.val + 2)
  let a : Fin n → Int := fun j => b j + s j
  0 ≤ k →
  let μ : Fin (n + 2) → Int := Fin.cons (γ 0 - S) (Fin.cons (γ 1) c)
  ∀ (w : V),
  form w w = 1 →
  w ∈ TauCeti.weightSpace ρ μ →
  (∀ i j : Fin (n + 2), i ≠ 0 → i < j → dE i j w = 0) →
  let rise : Int → Nat → Real :=
    fun x ℓ => Polynomial.eval (x : Real) (RisingFactorial Real ℓ)
  let moment : Nat → Real := fun ℓ =>
    Complex.re (form ((F ^ ℓ) w) ((F ^ ℓ) w))
  (∀ ℓ : Nat, Int.ofNat ℓ ≤ p →
    moment ℓ =
      (Nat.descFactorial (Int.toNat p) ℓ : Real) * (Nat.factorial ℓ : Real) *
        Finset.prod Finset.univ (fun j : Fin n => rise (a j) ℓ / rise (b j) ℓ) ∧
    0 < moment ℓ ∧
    ∀ j : Fin n, 0 < rise (a j) ℓ ∧ 0 < rise (b j) ℓ) ∧
  (F ^ (Int.toNat p + 1)) w = 0 ∧
  (∀ r t : Nat, Int.ofNat r + Int.ofNat t ≤ k → (F ^ r) w ≠ 0) ∧
  (∀ B : Int, γ 1 ≤ B → B ≤ γ 0 →
    0 ≤ γ 0 - B ∧
    (∀ i : Fin (n + 1), 0 ≤ B - γ (Fin.succ i) + Int.ofNat i.val) ∧
    (∀ j : Fin n, 0 ≤ B - c j + (Int.ofNat j.val + 1))) ∧
  (∀ j : Fin n,
    2 ≤ Int.ofNat j.val + 2 ∧ Int.ofNat j.val + 2 ≤ b j ∧
      a j = γ 1 - γ (Fin.succ (Fin.succ j)) + (Int.ofNat j.val + 2)) ∧
  H w = (k : Complex) • w ∧
  ((gW : Matrix (Fin (n + 2)) (Fin (n + 2)) Complex) =
    1 - Matrix.single 0 0 1 - Matrix.single 1 1 1 + Matrix.single 1 0 1 - Matrix.single 0 1 1) ∧
  W = IsNilpotent.exp F * IsNilpotent.exp (-E) * IsNilpotent.exp F
) := by
  exact _root_.RootStringNormMoments
#print axioms FinalReviewed_RootStringNormMoments

theorem FinalReviewed_SuTwoMomentIdentity : (
let L := LieAlgebra.SpecialLinear.sl (Fin 2) Complex
let SU := Matrix.specialUnitaryGroup (Fin 2) Complex
∀ (V : Type*) [NormedAddCommGroup V] [InnerProductSpace Complex V]
  [LieRingModule L V] [LieModule Complex L V] [Module.Finite Complex V],
  let D := LieModule.toEnd Complex L V
  let E := D (TauCeti.slFinTwoBasis Complex 0)
  let F := D (TauCeti.slFinTwoBasis Complex 1)
  let H := D (TauCeti.slFinTwoBasis Complex 2)
  letI : Module Rat (Module.End Complex V) :=
    Module.compHom (Module.End Complex V) (algebraMap Rat Complex)
  let W : Module.End Complex V :=
    IsNilpotent.exp F * IsNilpotent.exp (-E) * IsNilpotent.exp F
  ∀ (ρ : Representation Complex SU V),
    (∀ (A : L) (g : Real → SU), g 0 = 1 →
      (∀ i j : Fin 2, HasDerivAt (fun t => (g t).val i j) (A.val i j) 0) →
      ∀ x : V, HasDerivAt (fun t => ρ (g t) x) (D A x) 0) →
    (∀ (g : SU) (x y : V), Inner.inner Complex (ρ g x) (ρ g y) = Inner.inner Complex x y) →
    (∀ x y : V, Inner.inner Complex (E x) y = Inner.inner Complex x (F y)) →
    ∀ (k : Nat) (v : V), H v = (k : Complex) • v →
    let G : Polynomial Complex :=
      Finset.sum (Finset.range (Module.finrank Complex V)) (fun ℓ =>
        Polynomial.C ((Complex.ofReal (‖(F ^ ℓ) v‖ ^ 2)) / (Nat.factorial ℓ : Complex) ^ 2) *
          Polynomial.X ^ ℓ)
    Inner.inner Complex (W v) ((F ^ k) v) =
      Polynomial.eval (-1) (Nat.iterate Polynomial.derivative k G)
) := by
  exact _root_.SuTwoMomentIdentity
#print axioms FinalReviewed_SuTwoMomentIdentity

theorem FinalReviewed_IrreducibleSuTwoMomentsAndOverlap : (
let L := LieAlgebra.SpecialLinear.sl (Fin 2) Complex
let SU := Matrix.specialUnitaryGroup (Fin 2) Complex
∀ (V : Type*) [NormedAddCommGroup V] [InnerProductSpace Complex V]
  [LieRingModule L V] [LieModule Complex L V] [FiniteDimensional Complex V],
  let D := LieModule.toEnd Complex L V
  let E := D (TauCeti.slFinTwoBasis Complex 0)
  let F := D (TauCeti.slFinTwoBasis Complex 1)
  let H := D (TauCeti.slFinTwoBasis Complex 2)
  letI : Module Rat (Module.End Complex V) :=
    Module.compHom (Module.End Complex V) (algebraMap Rat Complex)
  let W : Module.End Complex V := IsNilpotent.exp F * IsNilpotent.exp (-E) * IsNilpotent.exp F
  ∀ (ρ : SU →* Module.End Complex V),
    (∀ (X : L) (g : Real → SU), g 0 = 1 →
      (∀ i j : Fin 2, HasDerivAt (fun t => (g t).val i j) (X.val i j) 0) →
      ∀ x : V, HasDerivAt (fun t => ρ (g t) x) (D X x) 0) →
    (∀ (g : SU) (x y : V),
      Inner.inner Complex (ρ g x) (ρ g y) = Inner.inner Complex x y) →
    (∀ x y : V, Inner.inner Complex (E x) y = Inner.inner Complex x (F y)) →
    ∀ (S : LieSubmodule Complex L V), LieModule.IsIrreducible Complex L S →
      ∀ (k : Nat) (v : S), v ≠ 0 → H (v : V) = (k : Complex) • (v : V) →
        ∃ (r : Nat) (e : LieModuleEquiv Complex L (TauCeti.Sl2Std Complex (k + 2 * r)) S)
          (c : Complex),
          let u : V := (e (TauCeti.Sl2Std.basis Complex (k + 2 * r)
            ⟨r, by omega⟩) : S)
          (v : V) = c • u ∧
          (∀ ℓ : Nat, ‖(F ^ ℓ) u‖ ^ 2 / ‖u‖ ^ 2 =
            (Nat.descFactorial (k + r) ℓ : Real) *
              Polynomial.eval ((r + 1 : Nat) : Real) (RisingFactorial Real ℓ)) ∧
          Inner.inner Complex (W u) ((F ^ k) u) / Complex.ofReal (‖u‖ ^ 2) =
            (-1 : Complex) ^ r * ((Nat.factorial (k + r) : Complex) / (Nat.factorial r : Complex))
) := by
  exact _root_.IrreducibleSuTwoMomentsAndOverlap
#print axioms FinalReviewed_IrreducibleSuTwoMomentsAndOverlap

theorem FinalReviewed_IrreducibleSuTwoMomentPolynomial : (
let L := LieAlgebra.SpecialLinear.sl (Fin 2) Complex
let SU := Matrix.specialUnitaryGroup (Fin 2) Complex
let toGL : SU →* Matrix.GeneralLinearGroup (Fin 2) Complex :=
  Unitary.toUnits.comp (Submonoid.inclusion Matrix.specialUnitaryGroup_le_unitaryGroup)
∀ (V : Type*) [NormedAddCommGroup V] [NormedSpace Complex V]
  [Module.Finite Complex V] [LieRingModule L V] [LieModule Complex L V]
  (ρ : Representation Complex SU V),
  letI : NormedSpace Real V := NormedSpace.restrictScalars Real Complex V
  let D := LieModule.toEnd Complex L V
  (∀ (A : L), Matrix.conjTranspose (A : Matrix (Fin 2) (Fin 2) Complex) =
      -(A : Matrix (Fin 2) (Fin 2) Complex) →
    ∀ (g : Real → SU),
      (∀ t : Real, (g t : Matrix (Fin 2) (Fin 2) Complex) =
        NormedSpace.exp ((t : Complex) • (A : Matrix (Fin 2) (Fin 2) Complex))) →
      ∀ x : V, HasDerivAt (fun t : Real => ρ (g t) x) (D A x) 0) →
  let E := D (LieAlgebra.SpecialLinear.single (0 : Fin 2) 1 Fin.zero_ne_one 1)
  let F := D (LieAlgebra.SpecialLinear.single (1 : Fin 2) 0 (Ne.symm Fin.zero_ne_one) 1)
  let H := D (LieAlgebra.SpecialLinear.singleSubSingle (0 : Fin 2) 1 1)
  ∀ (B : V →ₛₗ[starRingEnd Complex] V →ₗ[Complex] Complex),
    (∀ x y : V, B y x = star (B x y)) →
    (∀ x : V, x ≠ 0 → 0 < Complex.re (B x x)) →
    (∀ (g : SU) (x y : V), B (ρ g x) (ρ g y) = B x y) →
    (∀ x y : V, B (E x) y = B x (F y)) →
    ∀ (k : Nat) (v : V), H v = (k : Complex) • v →
    ∀ (r : Nat),
      let d := k + 2 * r
      let σ := (TauCeti.symPowerRep Complex 2 d).comp toGL
      let u := SymmetricPower.tprod Complex (fun i : Fin d =>
        Pi.basisFun Complex (Fin 2) (if i.val < k + r then 0 else 1))
      ∀ (ι : Representation.IntertwiningMap σ ρ), Function.Injective ι →
      ∀ (a : Complex),
        (∀ y : SymmetricPower Complex (Fin d) (Fin 2 → Complex),
          B (v - a • ι u) (ι y) = 0) →
        let z : Polynomial Complex := Polynomial.X
        let normalizedMomentPolynomial :=
          Finset.sum (Finset.range (k + r + 1)) (fun ℓ =>
            Polynomial.C (((Nat.choose (k + r) ℓ : Complex) *
              (Nat.choose (r + ℓ) ℓ : Complex))) * z ^ ℓ)
        normalizedMomentPolynomial =
          Finset.sum (Finset.range (r + 1)) (fun t =>
            Polynomial.C (((Nat.choose (k + r) t : Complex) *
              (Nat.choose r t : Complex))) * z ^ t * (1 + z) ^ (k + r - t))
) := by
  exact _root_.IrreducibleSuTwoMomentPolynomial
#print axioms FinalReviewed_IrreducibleSuTwoMomentPolynomial

theorem FinalReviewed_BranchingMomentDerivative : (
∀ (n : Nat) (γ : Fin (n + 2) → Int),
  Antitone γ →
  (∀ i : Fin (n + 2), 0 ≤ γ i) →
  ∀ (V : Type*) [AddCommGroup V] [Module Complex V] [Module.Finite Complex V]
    (ρ : Representation Complex (Matrix.GeneralLinearGroup (Fin (n + 2)) Complex) V),
  Representation.IsIrreducible ρ →
  ∀ (hpoly : TauCeti.IsPolynomialRep ρ),
  (∃ v : V, v ≠ 0 ∧ v ∈ TauCeti.weightSpace ρ γ ∧
    ∀ (i j : Fin (n + 2)) (hij : i < j) (z : Complex),
      ρ (TauCeti.transvectionUnit (ne_of_lt hij) z) v = v) →
  ∀ (form : LinearMap (starRingEnd Complex) V (Module.Dual Complex V)),
  (∀ x y : V, form y x = star (form x y)) →
  (∀ x : V, x ≠ 0 → 0 < Complex.re (form x x)) →
  (∀ (u : Matrix.unitaryGroup (Fin (n + 2)) Complex) (x y : V),
    form (ρ (Unitary.toUnits u) x) (ρ (Unitary.toUnits u) y) = form x y) →
  let dE : Fin (n + 2) → Fin (n + 2) → Module.End Complex V :=
    fun i j => TauCeti.IsRationalRep.differential
      (TauCeti.IsPolynomialRep.isRationalRep hpoly) (Matrix.single i j 1)
  (∀ (i j : Fin (n + 2)) (x y : V), form (dE i j x) y = form x (dE j i y)) →
  letI : Module Rat (Module.End Complex V) :=
    Module.compHom (Module.End Complex V) (algebraMap Rat Complex)
  let F := dE 1 0
  let E := dE 0 1
  let _H := dE 0 0 - dE 1 1
  let gW : Matrix.GeneralLinearGroup (Fin (n + 2)) Complex :=
    TauCeti.transvectionWeylElement (show (1 : Fin (n + 2)) ≠ 0 from Ne.symm Fin.zero_ne_one)
  let _W := ρ gW
  let _weylWord := IsNilpotent.exp F * IsNilpotent.exp (-E) * IsNilpotent.exp F
  ∀ (c : Fin n → Int),
  (∀ j : Fin n, γ (Fin.castSucc (Fin.succ j)) ≥ c j ∧ c j ≥ γ (Fin.succ (Fin.succ j))) →
  let p : Int := γ 0 - γ 1
  let s : Fin n → Int := fun j => c j - γ (Fin.succ (Fin.succ j))
  let S : Int := Finset.sum Finset.univ s
  let k : Int := p - S
  let b : Fin n → Int := fun j => γ 1 - c j + (Int.ofNat j.val + 2)
  let a : Fin n → Int := fun j => b j + s j
  0 ≤ k →
  let μ : Fin (n + 2) → Int := Fin.cons (γ 0 - S) (Fin.cons (γ 1) c)
  ∀ (w : V),
  form w w = 1 →
  w ∈ TauCeti.weightSpace ρ μ →
  (∀ i j : Fin (n + 2), i ≠ 0 → i < j → dE i j w = 0) →
  let K := Int.toNat k
  let P := Int.toNat p
  let T := Int.toNat S
  let rise : Int → Nat → Complex :=
    fun x ℓ => (Nat.ascFactorial (Int.toNat x) ℓ : Complex)
  let normSq : V → Real := fun v => Complex.re (form v v)
  let G : Polynomial Complex :=
    Finset.sum (Finset.range (P + 1)) (fun ℓ =>
      Polynomial.C (Complex.ofReal (normSq ((F ^ ℓ) w)) / (Nat.factorial ℓ : Complex) ^ 2) *
        Polynomial.X ^ ℓ)
  Polynomial.eval (-1) (Nat.iterate Polynomial.derivative K G) =
    (Nat.descFactorial P K : Complex) *
      Finset.prod Finset.univ (fun j : Fin n => rise (a j) K / rise (b j) K) *
      Finset.sum (Finset.range (T + 1)) (fun ℓ =>
        (-1 : Complex) ^ ℓ * (Nat.choose T ℓ : Complex) *
          Finset.prod Finset.univ (fun j : Fin n =>
            rise (a j + k) ℓ / rise (b j + k) ℓ))
) := by
  exact _root_.BranchingMomentDerivative
#print axioms FinalReviewed_BranchingMomentDerivative

theorem FinalReviewed_RisingFactorialRatioPolynomial : (
∀ (n : Nat) (γ : Fin (n + 2) → Int) (c : Fin n → Int),
  Antitone γ →
  (∀ i : Fin (n + 2), 0 ≤ γ i) →
  (∀ j : Fin n, γ (Fin.castSucc (Fin.succ j)) ≥ c j ∧
    c j ≥ γ (Fin.succ (Fin.succ j))) →
  let index : Fin n → Int := fun j => Int.ofNat (Fin.val (Fin.succ (Fin.succ j)))
  let p : Int := γ 0 - γ 1
  let s : Fin n → Int := fun j => c j - γ (Fin.succ (Fin.succ j))
  let S : Int := Finset.sum Finset.univ s
  let k : Int := p - S
  let b : Fin n → Int := fun j => γ 1 - c j + index j
  let a : Fin n → Int := fun j => b j + s j
  0 ≤ k →
  let base : Fin n → Nat := fun j => Int.toNat (b j + k)
  let D : Fin n → Complex := fun j => (Nat.ascFactorial (base j) (Int.toNat (s j)) : Complex)
  let ratio : Fin n → Nat → Complex := fun j ℓ =>
    (Nat.ascFactorial (Int.toNat (a j + k)) ℓ : Complex) /
      (Nat.ascFactorial (base j) ℓ : Complex)
  let Q : Polynomial Complex :=
    Polynomial.C (1 / Finset.prod Finset.univ D) *
      Finset.prod Finset.univ (fun j =>
        Polynomial.comp (RisingFactorial Complex (Int.toNat (s j)))
          (Polynomial.X + Polynomial.C (base j : Complex)))
  (∀ j : Fin n, 2 ≤ index j ∧ index j ≤ b j ∧
    a j = γ 1 - γ (Fin.succ (Fin.succ j)) + index j) ∧
  (∀ (j : Fin n) (ℓ : Nat),
    ratio j ℓ = (Nat.ascFactorial (base j + ℓ) (Int.toNat (s j)) : Complex) / D j) ∧
  (∀ ℓ : Nat, Polynomial.eval (ℓ : Complex) Q =
    Finset.prod Finset.univ (fun j => ratio j ℓ)) ∧
  Polynomial.degree Q = (Int.toNat S : WithBot Nat) ∧
  Polynomial.leadingCoeff Q = 1 / Finset.prod Finset.univ D
) := by
  exact _root_.RisingFactorialRatioPolynomial
#print axioms FinalReviewed_RisingFactorialRatioPolynomial

theorem FinalReviewed_PolynomialFiniteDifferenceIdentity : (
∀ (S : Nat) (Q : Polynomial Complex), Polynomial.degree Q ≤ (S : WithBot Nat) → Finset.sum (Finset.range (S + 1)) (fun ℓ => (-1 : Complex) ^ ℓ * (Nat.choose S ℓ : Complex) * Polynomial.eval (ℓ : Complex) Q) = (-1 : Complex) ^ S * (Nat.factorial S : Complex) * AddMonoidAlgebra.coeff Q S
) := by
  exact _root_.PolynomialFiniteDifferenceIdentity
#print axioms FinalReviewed_PolynomialFiniteDifferenceIdentity

theorem FinalReviewed_InitialWeylRootPowerOverlap : (
∀ (n : Nat) (γ : Fin (n + 2) → Int),
  Antitone γ →
  (∀ i : Fin (n + 2), 0 ≤ γ i) →
  ∀ (V : Type*) [AddCommGroup V] [Module Complex V] [Module.Finite Complex V]
    (ρ : Representation Complex (Matrix.GeneralLinearGroup (Fin (n + 2)) Complex) V),
  Representation.IsIrreducible ρ →
  ∀ (hpoly : TauCeti.IsPolynomialRep ρ),
  (∃ v : V, v ≠ 0 ∧ v ∈ TauCeti.weightSpace ρ γ ∧
    ∀ (i j : Fin (n + 2)) (hij : i < j) (z : Complex),
      ρ (TauCeti.transvectionUnit (ne_of_lt hij) z) v = v) →
  ∀ (form : LinearMap (starRingEnd Complex) V (Module.Dual Complex V)),
  (∀ x y : V, form y x = star (form x y)) →
  (∀ x : V, x ≠ 0 → 0 < Complex.re (form x x)) →
  (∀ (u : Matrix.unitaryGroup (Fin (n + 2)) Complex) (x y : V),
    form (ρ (Unitary.toUnits u) x) (ρ (Unitary.toUnits u) y) = form x y) →
  let dE : Fin (n + 2) → Fin (n + 2) → Module.End Complex V :=
    fun i j => TauCeti.IsRationalRep.differential
      (TauCeti.IsPolynomialRep.isRationalRep hpoly) (Matrix.single i j 1)
  (∀ (i j : Fin (n + 2)) (x y : V), form (dE i j x) y = form x (dE j i y)) →
  letI : Module Rat (Module.End Complex V) :=
    Module.compHom (Module.End Complex V) (algebraMap Rat Complex)
  let F := dE 1 0
  let E := dE 0 1
  let H := dE 0 0 - dE 1 1
  let gW : Matrix.GeneralLinearGroup (Fin (n + 2)) Complex :=
    TauCeti.transvectionWeylElement (show (1 : Fin (n + 2)) ≠ 0 from Ne.symm Fin.zero_ne_one)
  let W := ρ gW
  ∀ (c : Fin n → Int),
  (∀ j : Fin n, γ (Fin.castSucc (Fin.succ j)) ≥ c j ∧
    c j ≥ γ (Fin.succ (Fin.succ j))) →
  let index : Fin n → Int := fun j => Int.ofNat (Fin.val j) + 2
  let p : Int := γ 0 - γ 1
  let s : Fin n → Int := fun j => c j - γ (Fin.succ (Fin.succ j))
  let S : Int := Finset.sum Finset.univ s
  let k : Int := p - S
  let b : Fin n → Int := fun j => γ 1 - c j + index j
  let a : Fin n → Int := fun j => b j + s j
  0 ≤ k →
  let μ : Fin (n + 2) → Int := Fin.cons (γ 0 - S) (Fin.cons (γ 1) c)
  let denom : Fin n → Nat := fun j => Nat.ascFactorial (Int.toNat (b j)) (Int.toNat (s j))
  ((gW : Matrix (Fin (n + 2)) (Fin (n + 2)) Complex) =
    1 - Matrix.single 0 0 1 - Matrix.single 1 1 1 + Matrix.single 1 0 1 - Matrix.single 0 1 1) ∧
  W = IsNilpotent.exp F * IsNilpotent.exp (-E) * IsNilpotent.exp F ∧
  (∀ j : Fin n, 2 ≤ index j ∧ index j ≤ b j ∧
    a j = γ 1 - γ (Fin.succ (Fin.succ j)) + index j ∧ 0 < denom j) ∧
  ∀ (w : V),
    form w w = 1 →
    w ∈ TauCeti.weightSpace ρ μ →
    (∀ i j : Fin (n + 2), i ≠ 0 → i < j → dE i j w = 0) →
    let overlap : Complex := form (W w) ((F ^ Int.toNat k) w)
    H w = (k : Complex) • w ∧
      overlap = (-1 : Complex) ^ Int.toNat S * (Nat.factorial (Int.toNat p) : Complex) /
        Finset.prod Finset.univ (fun j : Fin n => (denom j : Complex)) ∧
      overlap ≠ 0
) := by
  exact _root_.InitialWeylRootPowerOverlap
#print axioms FinalReviewed_InitialWeylRootPowerOverlap

theorem FinalReviewed_RootPowerLeviHighestVectors : (
∀ (n : Nat) (γ : Fin (n + 2) → Int),
  Antitone γ →
  (∀ i : Fin (n + 2), 0 ≤ γ i) →
  ∀ (V : Type*) [AddCommGroup V] [Module Complex V] [Module.Finite Complex V]
    (ρ : Representation Complex (Matrix.GeneralLinearGroup (Fin (n + 2)) Complex) V),
  Representation.IsIrreducible ρ →
  ∀ (hpoly : TauCeti.IsPolynomialRep ρ),
  (∃ v : V, v ≠ 0 ∧ v ∈ TauCeti.weightSpace ρ γ ∧
    ∀ (i j : Fin (n + 2)) (hij : i < j) (z : Complex),
      ρ (TauCeti.transvectionUnit (ne_of_lt hij) z) v = v) →
  ∀ (B : LinearMap (starRingEnd Complex) V (Module.Dual Complex V)),
  (∀ x y : V, B y x = star (B x y)) →
  (∀ x : V, x ≠ 0 → 0 < Complex.re (B x x)) →
  (∀ (u : Matrix.unitaryGroup (Fin (n + 2)) Complex) (x y : V),
    B (ρ (Unitary.toUnits u) x) (ρ (Unitary.toUnits u) y) = B x y) →
  let dE : Fin (n + 2) → Fin (n + 2) → Module.End Complex V :=
    fun i j => TauCeti.IsRationalRep.differential
      (TauCeti.IsPolynomialRep.isRationalRep hpoly) (Matrix.single i j 1)
  (∀ (i j : Fin (n + 2)) (x y : V), B (dE i j x) y = B x (dE j i y)) →
  letI : Module Rat (Module.End Complex V) :=
    Module.compHom (Module.End Complex V) (algebraMap Rat Complex)
  let F := dE 1 0
  let E := dE 0 1
  let H := dE 0 0 - dE 1 1
  let gW : Matrix.GeneralLinearGroup (Fin (n + 2)) Complex :=
    TauCeti.transvectionWeylElement (show (1 : Fin (n + 2)) ≠ 0 from Ne.symm Fin.zero_ne_one)
  let W := ρ gW
  ∀ (c : Fin n → Int),
  (∀ j : Fin n, γ (Fin.castSucc (Fin.succ j)) ≥ c j ∧
    c j ≥ γ (Fin.succ (Fin.succ j))) →
  let p : Int := γ 0 - γ 1
  let s : Fin n → Int := fun j => c j - γ (Fin.succ (Fin.succ j))
  let S : Int := Finset.sum Finset.univ s
  let k : Int := p - S
  let bTail : Fin n → Int := fun j => γ 1 - c j + (Int.ofNat j.val + 2)
  let aTail : Fin n → Int := fun j => bTail j + s j
  0 ≤ k →
  let μ : Fin (n + 2) → Int := Fin.cons (γ 0 - S) (Fin.cons (γ 1) c)
  ((gW : Matrix (Fin (n + 2)) (Fin (n + 2)) Complex) =
    1 - Matrix.single 0 0 1 - Matrix.single 1 1 1 + Matrix.single 1 0 1 - Matrix.single 0 1 1) ∧
  W = IsNilpotent.exp F * IsNilpotent.exp (-E) * IsNilpotent.exp F ∧
  (∀ j : Fin n,
    2 ≤ Int.ofNat j.val + 2 ∧ Int.ofNat j.val + 2 ≤ bTail j ∧
      aTail j = γ 1 - γ (Fin.succ (Fin.succ j)) + (Int.ofNat j.val + 2)) ∧
  ∀ (w : V),
    B w w = 1 →
    w ∈ TauCeti.weightSpace ρ μ →
    (∀ i j : Fin (n + 2), i ≠ 0 → i < j → dE i j w = 0) →
    H w = (k : Complex) • w ∧
    ∀ (b d : Nat),
      Int.ofNat b + Int.ofNat d ≤ k →
      let _h : Int := k - Int.ofNat b - Int.ofNat d
      let v_b := (F ^ b) w
      let z_d := W ((F ^ d) w)
      let μ_b : Fin (n + 2) → Int :=
        Fin.cons (γ 0 - S - Int.ofNat b) (Fin.cons (γ 1 + Int.ofNat b) c)
      let ν_d : Fin (n + 2) → Int :=
        Fin.cons (γ 1 + Int.ofNat d) (Fin.cons (γ 0 - S - Int.ofNat d) c)
      (v_b ≠ 0 ∧ v_b ∈ TauCeti.weightSpace ρ μ_b ∧
        ∀ i j : Fin (n + 2), i ≠ 0 → i < j → dE i j v_b = 0) ∧
      (z_d ≠ 0 ∧ z_d ∈ TauCeti.weightSpace ρ ν_d ∧
        ∀ i j : Fin (n + 2), i ≠ 1 → j ≠ 1 → i < j → dE i j z_d = 0)
) := by
  exact _root_.RootPowerLeviHighestVectors
#print axioms FinalReviewed_RootPowerLeviHighestVectors

theorem FinalReviewed_WeylRootPowerOverlapTransfer : (
∀ (n : Nat) (γ : Fin (n + 2) → Int),
  Antitone γ →
  (∀ i : Fin (n + 2), 0 ≤ γ i) →
  ∀ (V : Type*) [AddCommGroup V] [Module Complex V] [Module.Finite Complex V]
    (ρ : Representation Complex (Matrix.GeneralLinearGroup (Fin (n + 2)) Complex) V)
    (hpoly : TauCeti.IsPolynomialRep ρ),
    Representation.IsIrreducible ρ →
    (∃ v : V, v ≠ 0 ∧ v ∈ TauCeti.weightSpace ρ γ ∧
      ∀ (i j : Fin (n + 2)) (hij : i < j) (z : Complex),
        ρ (TauCeti.transvectionUnit (ne_of_lt hij) z) v = v) →
    ∀ (B : LinearMap (starRingEnd Complex) V (Module.Dual Complex V)),
      (∀ x y : V, B y x = star (B x y)) →
      (∀ x : V, x ≠ 0 → 0 < Complex.re (B x x)) →
      (∀ (u : Matrix.unitaryGroup (Fin (n + 2)) Complex) (x y : V),
        B (ρ (Unitary.toUnits u) x) (ρ (Unitary.toUnits u) y) = B x y) →
      let dE : Fin (n + 2) → Fin (n + 2) → Module.End Complex V :=
        fun i j => TauCeti.IsRationalRep.differential
          (TauCeti.IsPolynomialRep.isRationalRep hpoly) (Matrix.single i j 1)
      (∀ (i j : Fin (n + 2)) (x y : V), B (dE i j x) y = B x (dE j i y)) →
      let F := dE 1 0
      let E := dE 0 1
      let _H := dE 0 0 - dE 1 1
      let W := ρ (TauCeti.transvectionWeylElement
        (show (1 : Fin (n + 2)) ≠ 0 from Ne.symm Fin.zero_ne_one))
      ∀ (c : Fin n → Int),
        (∀ j : Fin n, γ (Fin.castSucc (Fin.succ j)) ≥ c j ∧
          c j ≥ γ (Fin.succ (Fin.succ j))) →
        let p := γ 0 - γ 1
        let s : Fin n → Int := fun j => c j - γ (Fin.succ (Fin.succ j))
        let S := Finset.sum Finset.univ s
        let k := p - S
        let bTail : Fin n → Int := fun j => γ 1 - c j + (Int.ofNat j.val + 2)
        let _aTail : Fin n → Int := fun j => bTail j + s j
        0 ≤ k →
        let μ : Fin (n + 2) → Int := Fin.cons (γ 0 - S) (Fin.cons (γ 1) c)
        ∀ (w : V),
          B w w = 1 →
          w ∈ TauCeti.weightSpace ρ μ →
          (∀ i j : Fin (n + 2), i ≠ 0 → i < j → dE i j w = 0) →
          ∀ (b d : Nat),
            Int.ofNat b + Int.ofNat d ≤ k →
            let _h := k - Int.ofNat b - Int.ofNat d
            let _v_b := (F ^ b) w
            let z_d := (W * F ^ d) w
            W * F ^ d = (-E) ^ d * W ∧
              B z_d ((F ^ Int.toNat (k - Int.ofNat d)) w) =
                (-1 : Complex) ^ d * B (W w) ((F ^ Int.toNat k) w)
) := by
  exact _root_.WeylRootPowerOverlapTransfer
#print axioms FinalReviewed_WeylRootPowerOverlapTransfer

theorem FinalReviewed_AdmissibleBranchParameters : (
∀ (n : Nat) (γ : Fin (n + 2) → Int),
  Antitone γ →
  (∀ i : Fin (n + 2), 0 ≤ γ i) →
  ∀ (V : Type*) [AddCommGroup V] [Module Complex V] [Module.Finite Complex V]
    (ρ : Representation Complex (Matrix.GeneralLinearGroup (Fin (n + 2)) Complex) V),
  Representation.IsIrreducible ρ →
  ∀ (hpoly : TauCeti.IsPolynomialRep ρ),
  (∃ v : V, v ≠ 0 ∧ v ∈ TauCeti.weightSpace ρ γ ∧
    ∀ (i j : Fin (n + 2)) (hij : i < j) (z : Complex),
      ρ (TauCeti.transvectionUnit (ne_of_lt hij) z) v = v) →
  ∀ (form : V →ₛₗ[starRingEnd Complex] V →ₗ[Complex] Complex),
  (∀ x y : V, form y x = star (form x y)) →
  (∀ x : V, x ≠ 0 → 0 < Complex.re (form x x)) →
  (∀ (u : Matrix.unitaryGroup (Fin (n + 2)) Complex) (x y : V),
    form (ρ (Unitary.toUnits u) x) (ρ (Unitary.toUnits u) y) = form x y) →
  let dE : Fin (n + 2) → Fin (n + 2) → Module.End Complex V :=
    fun i j => TauCeti.IsRationalRep.differential
      (TauCeti.IsPolynomialRep.isRationalRep hpoly) (Matrix.single i j 1)
  (∀ (i j : Fin (n + 2)) (x y : V), form (dE i j x) y = form x (dE j i y)) →
  let axis₀ : Fin (n + 2) := 0
  let axis₁ : Fin (n + 2) := 1
  let F := dE axis₁ axis₀
  let E := dE axis₀ axis₁
  let _H := dE axis₀ axis₀ - dE axis₁ axis₁
  letI : Module Rat (Module.End Complex V) :=
    Module.compHom (Module.End Complex V) (algebraMap Rat Complex)
  let gW : Matrix.GeneralLinearGroup (Fin (n + 2)) Complex :=
    TauCeti.transvectionWeylElement (show axis₁ ≠ axis₀ from Ne.symm Fin.zero_ne_one)
  let W := ρ gW
  ∀ (c : Fin n → Int),
  (∀ j : Fin n, γ (Fin.castSucc (Fin.succ j)) ≥ c j ∧ c j ≥ γ (Fin.succ (Fin.succ j))) →
  let p := γ axis₀ - γ axis₁
  let s : Fin n → Int := fun j => c j - γ (Fin.succ (Fin.succ j))
  let S := Finset.sum Finset.univ s
  let k := p - S
  let bTail : Fin n → Int := fun j => γ axis₁ - c j + (Int.ofNat j.val + 2)
  let aTail : Fin n → Int := fun j => bTail j + s j
  0 ≤ k →
  let leviWeight : Int → Fin (n + 1) → Int := fun A => Fin.cons A c
  let omittedWeight : Int → Int := fun A => γ axis₀ - S - (A - γ axis₁)
  let sourceWeight : Int → Fin (n + 2) → Int :=
    fun B => Fin.cons (omittedWeight B) (leviWeight B)
  let targetWeight : Int → Fin (n + 2) → Int :=
    fun D => Fin.cons D (Fin.cons (omittedWeight D) c)
  let isLeviHighest : Fin (n + 2) → Int → V → Prop := fun omitted A v =>
    (∀ i : Fin (n + 1),
      dE (Fin.succAbove omitted i) (Fin.succAbove omitted i) v =
        (Int.cast (leviWeight A i) : Complex) • v) ∧
    (∀ i j : Fin (n + 1), i < j →
      dE (Fin.succAbove omitted i) (Fin.succAbove omitted j) v = 0)
  let occurs : Fin (n + 2) → Int → Prop :=
    fun omitted A => ∃ v : V, v ≠ 0 ∧ isLeviHighest omitted A v
  let rootWeight : Fin (n + 2) → Int := Fin.cons (-1) (Fin.cons 1 (fun _ : Fin n => 0))
  ((gW : Matrix (Fin (n + 2)) (Fin (n + 2)) Complex) =
    1 - Matrix.single axis₀ axis₀ 1 - Matrix.single axis₁ axis₁ 1 +
      Matrix.single axis₁ axis₀ 1 - Matrix.single axis₀ axis₁ 1) ∧
  W = IsNilpotent.exp F * IsNilpotent.exp (-E) * IsNilpotent.exp F ∧
  (∀ j : Fin n, 2 ≤ Int.ofNat j.val + 2 ∧ Int.ofNat j.val + 2 ≤ bTail j ∧
    aTail j = γ axis₁ - γ (Fin.succ (Fin.succ j)) + (Int.ofNat j.val + 2)) ∧
  (∀ A : Int,
    (TauCeti.Interlaces γ (leviWeight A) ↔ γ axis₁ ≤ A ∧ A ≤ γ axis₀) ∧
    (occurs axis₀ A ↔ TauCeti.Interlaces γ (leviWeight A)) ∧
    (occurs axis₁ A ↔ TauCeti.Interlaces γ (leviWeight A)) ∧
    (∀ v : V, isLeviHighest axis₀ A v → v ∈ TauCeti.weightSpace ρ (sourceWeight A)) ∧
    (∀ v : V, isLeviHighest axis₁ A v → v ∈ TauCeti.weightSpace ρ (targetWeight A))) ∧
  ∀ (B D h : Int),
    let b := B - γ axis₁
    let d := D - γ axis₁
    (occurs axis₀ B ∧ occurs axis₁ D ∧ 0 ≤ h ∧
      ∀ i : Fin (n + 2), targetWeight D i = sourceWeight B i + h * rootWeight i) ↔
    (0 ≤ b ∧ 0 ≤ d ∧ b + d ≤ k ∧ h = p - S - b - d)
) := by
  exact _root_.AdmissibleBranchParameters
#print axioms FinalReviewed_AdmissibleBranchParameters

theorem FinalReviewed_RankFourUnitVectorOverlap : (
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
) := by
  exact _root_.RankFourUnitVectorOverlap
#print axioms FinalReviewed_RankFourUnitVectorOverlap

theorem FinalReviewed_MolevNormalizedLowererHighestness : (
∀ {n : Nat} {V : Type*} [AddCommGroup V] [Module Complex V]
    (D : MolevLowererDetail.MatrixAction n V) (μ : Fin (n + 1) → Int) (v : V),
  MolevLowererDetail.LeviHighest D μ v →
  ∀ i a b : Fin (n + 1), a < b →
    MolevLowererDetail.root D a.castSucc b.castSucc (MolevLowererDetail.lowerer D i v) = 0
) := by
  exact _root_.MolevNormalizedLowererHighestness
#print axioms FinalReviewed_MolevNormalizedLowererHighestness

theorem FinalReviewed_MolevCapelliScalarAction : (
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
  exact _root_.MolevCapelliScalarAction
#print axioms FinalReviewed_MolevCapelliScalarAction

theorem FinalReviewed_MolevCapelliRaiseLowerEvaluation : (
∀ {n : Nat} {V : Type*} [AddCommGroup V] [Module Complex V],
  MolevCapelliEvaluationSupport.MolevCapelliRaiseLowerEvaluationType (n := n) (V := V)
) := by
  exact _root_.MolevCapelliRaiseLowerEvaluation
#print axioms FinalReviewed_MolevCapelliRaiseLowerEvaluation

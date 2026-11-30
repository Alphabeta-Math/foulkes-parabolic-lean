import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.FinRange
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.LinearAlgebra.SesquilinearForm.Basic
import Mathlib.LinearAlgebra.UnitaryGroup
import TauCeti.RepresentationTheory.ClassicalGroups.Differential.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Transvection

noncomputable def BranchingStepNormRatio : Prop :=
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
private theorem rotated_axis_castSucc {n : Nat} (i : Fin (n + 1)) :
    Fin.lastCases (0 : Fin (n + 2)) Fin.succ (Fin.castSucc i) =
      Fin.castSucc i + (1 : Fin (n + 2)) := by
  rw [Fin.lastCases_castSucc]
  ext
  have hi : i.val < n + 1 := i.isLt
  change i.val + 1 = (i.val + 1) % (n + 2)
  exact (Nat.mod_eq_of_lt (Nat.succ_lt_succ hi)).symm

private theorem rotated_axis_last (n : Nat) :
    Fin.lastCases (0 : Fin (n + 2)) Fin.succ (Fin.last (n + 1)) =
      Fin.last (n + 1) + (1 : Fin (n + 2)) := by
  rw [Fin.lastCases_last]
  ext
  change 0 = (n + 2) % (n + 2)
  exact (Nat.mod_self _).symm

private theorem greater_indices {n : Nat} (i : Fin (n + 1)) :
    Finset.filter (fun j : Fin (n + 1) => i < j) Finset.univ = Finset.Ioi i :=
  Finset.filter_lt_eq_Ioi

private theorem ordered_action {n : Nat} {V : Type*} [AddCommGroup V] [Module Complex V]
    (ops : Fin (n + 1) → Module.End Complex V) (top : V) :
    (List.prod (List.ofFn ops)) top =
      List.foldr (fun i v => ops i v) top (List.finRange (n + 1)) := by
  rw [List.ofFn_eq_map]
  generalize List.finRange (n + 1) = indices
  induction indices with
  | nil => rfl
  | cons i indices ih =>
    change ops i ((List.prod (List.map ops indices)) top) = _
    rw [ih]
    rfl

private theorem norm_axis₁ (n : Nat) :
    (⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ n)⟩ : Fin (n + 2)) = 1 := rfl

private theorem branch_weight_construction {n : Nat} (B : Int) (c : Fin n → Int) :
    (Fin.cons B c : Fin (n + 1) → Int) = (Fin.cases B c : Fin (n + 1) → Int) := rfl

private theorem form_symmetry {V : Type*} [AddCommGroup V] [Module Complex V]
    (form : LinearMap (starRingEnd Complex) V (Module.Dual Complex V))
    (h : ∀ x y : V, star (form y x) = form x y) :
    LinearMap.IsSymm form := ⟨fun x y => h y x⟩

private theorem unitary_invariance {n : Nat} {V : Type*} [AddCommGroup V] [Module Complex V]
    (ρ : Representation Complex (Matrix.GeneralLinearGroup (Fin (n + 2)) Complex) V)
    (form : LinearMap (starRingEnd Complex) V (Module.Dual Complex V))
    (h : ∀ (u : Matrix.unitaryGroup (Fin (n + 2)) Complex) (x y : V),
      form (ρ (Unitary.toUnits u) x) (ρ (Unitary.toUnits u) y) = form x y)
    (g : Matrix.GeneralLinearGroup (Fin (n + 2)) Complex)
    (hg : Matrix.conjTranspose (g : Matrix (Fin (n + 2)) (Fin (n + 2)) Complex) *
      (g : Matrix (Fin (n + 2)) (Fin (n + 2)) Complex) = 1) (x y : V) :
    form (ρ g x) (ρ g y) = form x y := by
  let u : Matrix.unitaryGroup (Fin (n + 2)) Complex :=
    ⟨g.val, Matrix.mem_unitaryGroup_iff'.2 hg⟩
  have hu : Unitary.toUnits u = g := Units.ext rfl
  simpa only [hu] using h u x y

private theorem rotated_zip {n : Nat} {V : Type*} [AddCommGroup V] [Module Complex V]
    (X : Fin (n + 2) → Fin (n + 2) → Module.End Complex V)
    (i : Fin (n + 1)) (path : List (Fin (n + 1))) :
    let relabel : Fin (n + 2) → Fin (n + 2) := fun j => j + 1
    let e : Fin (n + 2) → Fin (n + 2) → Module.End Complex V :=
      fun j k => X (relabel j) (relabel k)
    let middle := List.map Fin.castSucc path
    List.zipWith e (middle ++ [Fin.last (n + 1)]) (Fin.castSucc i :: middle) =
      List.zipWith X (List.map Fin.succ path ++ [0]) (List.map Fin.succ (i :: path)) := by
  intro relabel e middle
  have hs (j : Fin (n + 1)) : relabel (Fin.castSucc j) = Fin.succ j := by
    dsimp [relabel]
    rw [← rotated_axis_castSucc, Fin.lastCases_castSucc]
  have hl : relabel (Fin.last (n + 1)) = 0 := by
    dsimp [relabel]
    rw [← rotated_axis_last, Fin.lastCases_last]
  have hm : List.map relabel middle = List.map Fin.succ path := by
    simp only [middle, List.map_map, Function.comp_def, hs]
  have hr : List.map relabel (middle ++ [Fin.last (n + 1)]) =
      List.map Fin.succ path ++ [0] := by
    simp only [List.map_append, hm, List.map_cons, List.map_nil, hl]
  have hc : List.map relabel (Fin.castSucc i :: middle) = List.map Fin.succ (i :: path) := by
    simp only [List.map_cons, hs, hm]
  rw [← hr, ← hc, List.zipWith_map]

private theorem lowering_construction {n : Nat} {V : Type*} [AddCommGroup V] [Module Complex V]
    (X : Fin (n + 2) → Fin (n + 2) → Module.End Complex V) (i : Fin (n + 1)) :
    let shiftedDiagonal : Fin (n + 1) → Module.End Complex V := fun j =>
      X (Fin.succ j) (Fin.succ j) - (Fin.val j : Complex) • 1
    let relabel : Fin (n + 2) → Fin (n + 2) := fun j => j + 1
    let e : Fin (n + 2) → Fin (n + 2) → Module.End Complex V :=
      fun j k => X (relabel j) (relabel k)
    let h : Fin (n + 1) → Module.End Complex V := fun j =>
      e (Fin.castSucc j) (Fin.castSucc j) - (Nat.cast j.val : Complex) • 1
    let greater := Finset.filter (fun j : Fin (n + 1) => i < j) Finset.univ
    (Finset.sum (Finset.powerset (Finset.Ioi i)) fun intermediates =>
      let path := Finset.sort intermediates
      let complement := Finset.sort (Finset.Ioi i \ intermediates)
      let rows := List.map Fin.succ path ++ [0]
      let columns := List.map Fin.succ (i :: path)
      List.prod (List.zipWith X rows columns) *
        List.prod (List.map (fun j => shiftedDiagonal i - shiftedDiagonal j) complement)) =
    (Finset.sum (Finset.powerset greater) fun chain =>
      let middle := List.map Fin.castSucc (Finset.sort chain (· ≤ ·))
      let rootProduct := List.prod
        (List.zipWith e (middle ++ [Fin.last (n + 1)]) (Fin.castSucc i :: middle))
      let cartanProduct := List.prod
        (List.map (fun j => h i - h j) (Finset.sort (greater \ chain) (· ≤ ·)))
      rootProduct * cartanProduct) := by
  intro shiftedDiagonal relabel e h greater
  have hg : greater = Finset.Ioi i := greater_indices i
  have hd : h = shiftedDiagonal := by
    funext j
    dsimp [h, e, relabel, shiftedDiagonal]
    rw [← rotated_axis_castSucc, Fin.lastCases_castSucc]
  rw [hg, hd]
  apply Finset.sum_congr rfl
  intro chain _
  let path := Finset.sort chain (fun a b : Fin (n + 1) => a ≤ b)
  let cartan := List.prod (List.map (fun j => shiftedDiagonal i - shiftedDiagonal j)
    (Finset.sort (Finset.Ioi i \ chain) (fun a b : Fin (n + 1) => a ≤ b)))
  exact congrArg (fun word : List (Module.End Complex V) => List.prod word * cartan)
    (rotated_zip X i path).symm

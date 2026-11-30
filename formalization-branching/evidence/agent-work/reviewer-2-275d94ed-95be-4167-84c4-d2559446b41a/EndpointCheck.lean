import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.LinearAlgebra.SesquilinearForm.Basic
import Mathlib.RepresentationTheory.Irreducible
import TauCeti.RepresentationTheory.ClassicalGroups.Differential.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Transvection

noncomputable def BranchingSquaredNorm : Prop :=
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

#check LinearMap.isSymm_def
#check TauCeti.transvectionWeylElement

import TauCeti.RepresentationTheory.ClassicalGroups.Differential.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Transvection
import TauCeti.RepresentationTheory.ClassicalGroups.Weight.Differential
import TauCeti.RepresentationTheory.ClassicalGroups.Branching.Canonical
import TauCeti.RepresentationTheory.ClassicalGroups.Branching.ContravariantForm
import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.ContravariantForm
import TauCeti.RepresentationTheory.ClassicalGroups.GelfandTsetlin.Basis
import TauCeti.Algebra.Lie.Sl2.Classification
import TauCeti.Algebra.Lie.Sl2.CompleteReducibility
import FoulkesBranching.BranchingRaisingCoefficient
import FoulkesBranching.BranchingSquaredNorm

set_option maxHeartbeats 2000000

private theorem branchingStepNormRatio_fold {I V : Type*} [AddCommGroup V] [Module Complex V]
    (f : I → Module.End Complex V) (l : List I) (v : V) :
    ((l.map f).prod) v = l.foldr (fun i w => f i w) v := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [List.map_cons, List.prod_cons, mul_apply_eq_comp, List.foldr_cons, ih]

private theorem branchingStepNormRatio_real_smul {V : Type*} [AddCommGroup V] [Module Complex V]
    (form : LinearMap (starRingEnd Complex) V (Module.Dual Complex V)) (r : Real) (v : V) :
    (form ((r : Complex) • v) ((r : Complex) • v)).re = r ^ 2 * (form v v).re := by
  have hleft : form ((r : Complex) • v) = (r : Complex) • form v := by
    rw [map_smulₛₗ]
    change star (r : Complex) • form v = (r : Complex) • form v
    rw [Complex.star_def, Complex.conj_ofReal]
  have hright : form v ((r : Complex) • v) = (r : Complex) * form v v :=
    map_smul (form v) _ _
  rw [hleft, LinearMap.smul_apply, hright]
  change ((r : Complex) * ((r : Complex) * form v v)).re = _
  rw [Complex.re_ofReal_mul, Complex.re_ofReal_mul, pow_two, mul_assoc]

private def branchingStepNormRatio_factorial (a : Int) : Real :=
  (a.toNat.factorial : Real)

private theorem branchingStepNormRatio_arithmetic {I J : Type*} [Fintype I] [Fintype J]
    (a : I → Int) (d : J → Int) (t : Int) (K : Real)
    (ha : ∀ i, 0 ≤ a i) (hd : ∀ j, 0 ≤ d j) (ht : 0 ≤ t) (hK : 0 < K) :
    let fac := branchingStepNormRatio_factorial
    (K * fac t / ((∏ i, fac (a i + 1)) * ∏ j, fac (d j + 1))) /
        (K * fac (t + 1) / ((∏ i, fac (a i)) * ∏ j, fac (d j))) =
      1 / ((((t + 1 : Int) : Real) * ∏ i, ((a i + 1 : Int) : Real)) *
        ∏ j, ((d j + 1 : Int) : Real)) := by
  classical
  dsimp only
  have hfac (x : Int) : 0 < branchingStepNormRatio_factorial x := by
    unfold branchingStepNormRatio_factorial
    exact_mod_cast Nat.factorial_pos x.toNat
  -- Xiao (2), followed by Nat.factorial_succ on nonnegative integer arguments.
  have hsucc (x : Int) (hx : 0 ≤ x) :
      branchingStepNormRatio_factorial (x + 1) =
        ((x + 1 : Int) : Real) * branchingStepNormRatio_factorial x := by
    have hnat : (x + 1).toNat = x.toNat + 1 := by omega
    unfold branchingStepNormRatio_factorial
    rw [hnat, Nat.factorial_succ, Nat.cast_mul]
    congr 1
    exact_mod_cast (show ((x.toNat + 1 : Nat) : Int) = x + 1 by omega)
  have hpos (x : Int) (hx : 0 ≤ x) : 0 < ((x + 1 : Int) : Real) := by
    exact_mod_cast (show 0 < x + 1 by omega)
  have ha' := Finset.prod_pos (s := (Finset.univ : Finset I)) (fun i _ => hpos (a i) (ha i))
  have hd' := Finset.prod_pos (s := (Finset.univ : Finset J)) (fun j _ => hpos (d j) (hd j))
  have hfa := Finset.prod_pos (s := (Finset.univ : Finset I)) (fun i _ => hfac (a i))
  have hfd := Finset.prod_pos (s := (Finset.univ : Finset J)) (fun j _ => hfac (d j))
  simp only [hsucc t ht, fun i => hsucc (a i) (ha i), fun j => hsucc (d j) (hd j),
    Finset.prod_mul_distrib]
  field_simp [hK.ne', (hfac t).ne', (hpos t ht).ne', ha'.ne', hd'.ne', hfa.ne', hfd.ne']

theorem BranchingStepNormRatio : (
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
) :=
(by
  classical
  intro n V _ _ _ ρ hPolynomial hirr γ c hγ hnonneg hc p s S k b a hk
    X F E H W form hsym hpos hunit hadj axis top htop hdiag hhigh
    μ shiftedDiagonal lowering ξ A tailProduct normSq N
  -- Xiao (1) applies on the endpoint's ordered vectors and in its strict raising range.
  have hraising := (BranchingRaisingCoefficient n V ρ hPolynomial hirr γ c hγ hnonneg
    hc hk form hsym hpos hunit hadj top htop hdiag hhigh).2.1
  -- For Xiao (2), cited there from Molev Proposition 2.4, BranchingSquaredNorm
  -- obtains the common scale by the adjoint recurrence and factorial telescoping
  -- in the given form. The Cartan factors act on B+1 in that recurrence
  -- (docs/research/branching-support/ADJOINT_NORM_ROUTE.md).
  have hsym' : LinearMap.IsSymm form := ⟨fun x y => hsym y x⟩
  have hunit' (g : Matrix.GeneralLinearGroup (Fin (n + 2)) Complex)
      (hg : Matrix.conjTranspose (g : Matrix (Fin (n + 2)) (Fin (n + 2)) Complex) * g.val = 1)
      (x y : V) : form (ρ g x) (ρ g y) = form x y := by
    let u : Matrix.unitaryGroup (Fin (n + 2)) Complex :=
      ⟨g.val, Matrix.mem_unitaryGroup_iff'.mpr hg⟩
    have hu : Unitary.toUnits u = g := Units.ext (Unitary.val_toUnits_apply u)
    rw [← hu]
    exact hunit u x y
  -- Match the cyclic relabeling, each ordered path, and the product's action
  -- with the norm supplier's fold. Endomorphism multiplication is composition.
  let rotate : Fin (n + 2) → Fin (n + 2) := fun i => i + 1
  have hrotate (i : Fin (n + 1)) : rotate i.castSucc = i.succ := by
    apply Fin.ext
    change (i.castSucc + 1 : Fin (n + 2)).val = i.succ.val
    rw [Fin.val_add, Fin.val_castSucc, Fin.val_one, Fin.val_succ, Nat.mod_eq_of_lt]
    omega
  have hlast : rotate (Fin.last (n + 1)) = 0 := by
    apply Fin.ext
    change (Fin.last (n + 1) + 1).val = 0
    rw [Fin.val_add, Fin.val_last, Fin.val_one, Nat.mod_self]
  have haxis (i : Fin (n + 2)) : rotate i = axis i := by
    change rotate i = Fin.lastCases 0 Fin.succ i
    induction i using Fin.lastCases with
    | last => rw [Fin.lastCases_last]; exact hlast
    | cast i => rw [Fin.lastCases_castSucc]; exact hrotate i
  let e : Fin (n + 2) → Fin (n + 2) → Module.End Complex V :=
    fun i j => X (rotate i) (rotate j)
  let h : Fin (n + 1) → Module.End Complex V :=
    fun i => e i.castSucc i.castSucc - (i.val : Complex) • 1
  let lower : Fin (n + 1) → Module.End Complex V := fun i =>
    let greater := Finset.univ.filter (fun j : Fin (n + 1) => i < j)
    ∑ chain ∈ greater.powerset,
      let middle := List.map Fin.castSucc (chain.sort (· ≤ ·))
      (List.zipWith e (middle ++ [Fin.last (n + 1)]) (i.castSucc :: middle)).prod *
        (((greater \ chain).sort (· ≤ ·)).map (fun j => h i - h j)).prod
  let ξFold : Int → V := fun B =>
    (List.finRange (n + 1)).foldr
      (fun i v => (lower i ^ (γ i.castSucc - Fin.cons (α := fun _ => Int) B c i).toNat) v) top
  have hshift (i : Fin (n + 1)) : h i = shiftedDiagonal i := by
    change X (rotate i.castSucc) (rotate i.castSucc) - (i.val : Complex) • 1 = _
    rw [hrotate]
  have hzip (l r : List (Fin (n + 2))) :
      List.zipWith e l r = List.zipWith X (l.map rotate) (r.map rotate) :=
    (List.zipWith_map (f := X)).symm
  have hlower (i : Fin (n + 1)) : lower i = lowering i := by
    dsimp only [lower, lowering]
    rw [Finset.filter_lt_eq_Ioi]
    apply Finset.sum_congr rfl
    intro chain _
    simp only [hzip, List.map_append, List.map_cons, List.map_nil, List.map_map,
      Function.comp_def, hrotate, hlast, hshift]
  have hrow (B : Int) (i : Fin (n + 1)) :
      Fin.cons (α := fun _ => Int) B c i = μ B i := rfl
  have hvector (B : Int) : ξFold B = ξ B := by
    dsimp only [ξFold, ξ]
    rw [List.ofFn_eq_map, branchingStepNormRatio_fold]
    simp only [hlower, hrow]
  obtain ⟨K, hK, hnorm⟩ := BranchingSquaredNorm n γ hγ hnonneg c
    (fun j => ⟨(hc j).2, (hc j).1⟩) hk V ρ hPolynomial hirr form hsym' hpos hunit'
    hadj top htop
    (show ∀ i, e i i top = (γ i : Complex) • top from fun i => by
      simpa only [e, haxis] using hdiag i)
    (show ∀ i j, i < j → e i j top = 0 from fun i j hij => by
      simpa only [e, haxis] using hhigh i j hij)
  let fac := branchingStepNormRatio_factorial
  let firstArg (B : Int) (i : Fin (n + 1)) : Int := B - γ i.succ + (i.val : Int)
  let tailArg (B : Int) (j : Fin n) : Int := B - c j + (j.val : Int) + 1
  have hformula (B : Int) (hlo : γ 1 ≤ B) (hhi : B ≤ γ 0) :
      N B = K * fac (γ 0 - B) /
        ((∏ i, fac (firstArg B i)) * ∏ j, fac (tailArg B j)) := by
    have hs := (hnorm B hlo hhi).2.2.2
    change (form (ξFold B) (ξFold B)).re = K * fac (γ 0 - B) /
      ((∏ i, fac (firstArg B i)) * ∏ j, fac (tailArg B j)) at hs
    rw [hvector] at hs
    exact hs
  intro B hlo hhi
  have ha (i : Fin (n + 1)) : 0 ≤ firstArg B i := by
    have hi : (1 : Fin (n + 2)) ≤ i.succ := by
      rw [Fin.le_iff_val_le_val, Fin.val_one, Fin.val_succ]
      omega
    have h := hγ hi
    dsimp only [firstArg]
    omega
  have hd (j : Fin n) : 0 ≤ tailArg B j := by
    have hj : (1 : Fin (n + 2)) ≤ j.succ.castSucc := by
      rw [Fin.le_iff_val_le_val, Fin.val_one, Fin.val_castSucc, Fin.val_succ]
      omega
    have hg := hγ hj
    have h := (hc j).1
    dsimp only [tailArg]
    omega
  let t := γ 0 - (B + 1)
  have ht : 0 ≤ t := by dsimp only [t]; omega
  have htopArg : γ 0 - B = t + 1 := by dsimp only [t]; omega
  have hfirst (i : Fin (n + 1)) : firstArg (B + 1) i = firstArg B i + 1 := by
    dsimp only [firstArg]
    omega
  have htail (j : Fin n) : tailArg (B + 1) j = tailArg B j + 1 := by
    dsimp only [tailArg]
    omega
  have hA : (A B : Real) = ((t + 1 : Int) : Real) * ∏ i, ((firstArg B i + 1 : Int) : Real) := by
    simp only [A, htopArg, Int.cast_mul, Int.cast_prod]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    simp only [firstArg, Fin.val_succ, Int.ofNat_eq_natCast, Int.natCast_succ, add_assoc]
  have hC : tailProduct B = ∏ j, ((tailArg B j + 1 : Int) : Real) := by
    dsimp only [tailProduct]
    apply Finset.prod_congr rfl
    intro j _
    simp only [tailArg, Fin.val_succ, Int.ofNat_eq_natCast, Nat.cast_add, Nat.cast_one, add_assoc]
  have hratio : N (B + 1) / N B = 1 / ((A B : Real) * tailProduct B) := by
    rw [hformula (B + 1) (by omega) (by omega), hformula B hlo hhi.le, htopArg, hA, hC]
    simp only [hfirst, htail]
    exact branchingStepNormRatio_arithmetic (firstArg B) (tailArg B) t K ha hd ht hK
  refine ⟨hratio, ?_⟩
  -- Xiao (3) uses (1) once more. The left factor of the form conjugates
  -- the scalar A_B, which is the image of a real integer.
  have hraise : F (ξ B) = (A B : Complex) • ξ (B + 1) :=
    (hraising B hlo hhi.le).2.2.2 hhi
  have hscale : normSq (F (ξ B)) = (A B : Real)^2 * N (B + 1) := by
    change (form (F (ξ B)) (F (ξ B))).re = (A B : Real)^2 * (form (ξ (B + 1)) (ξ (B + 1))).re
    rw [hraise, ← Complex.ofReal_intCast (A B)]
    exact branchingStepNormRatio_real_smul form (A B : Real) (ξ (B + 1))
  have hposCast (x : Int) (hx : 0 ≤ x) : 0 < ((x + 1 : Int) : Real) := by
    exact_mod_cast (show 0 < x + 1 by omega)
  have hA0 : (A B : Real) ≠ 0 := by
    rw [hA]
    exact (mul_pos (hposCast t ht) (Finset.prod_pos (fun i _ => hposCast _ (ha i)))).ne'
  have hC0 : tailProduct B ≠ 0 := by
    rw [hC]
    exact (Finset.prod_pos (fun j _ => hposCast _ (hd j))).ne'
  rw [hscale, mul_div_assoc, hratio]
  field_simp [hA0, hC0])

#print axioms BranchingStepNormRatio

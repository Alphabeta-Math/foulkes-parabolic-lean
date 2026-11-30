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

set_option maxHeartbeats 2000000

namespace BranchingSquaredNormDetail

private def row {n : Nat} (c : Fin n → Int) (B : Int) : Fin (n + 1) → Int :=
  Fin.cases B c

private def diagonal {n : Nat} {V : Type*} [AddCommGroup V] [Module Complex V]
    (X : Fin (n + 2) → Fin (n + 2) → Module.End Complex V) (i : Fin (n + 1)) :
    Module.End Complex V :=
  X i.succ i.succ - (i.val : Complex) • 1

private def chainTerm {n : Nat} {V : Type*} [AddCommGroup V] [Module Complex V]
    (X : Fin (n + 2) → Fin (n + 2) → Module.End Complex V)
    (i : Fin (n + 1)) (chain : Finset (Fin (n + 1))) : Module.End Complex V :=
  let path := Finset.sort chain
  let complement := Finset.sort (Finset.Ioi i \ chain)
  let rows := List.map Fin.succ path ++ [0]
  let columns := List.map Fin.succ (i :: path)
  List.prod (List.zipWith X rows columns) *
    List.prod (List.map (fun j => diagonal X i - diagonal X j) complement)

private def lowerer {n : Nat} {V : Type*} [AddCommGroup V] [Module Complex V]
    (X : Fin (n + 2) → Fin (n + 2) → Module.End Complex V) (i : Fin (n + 1)) :
    Module.End Complex V :=
  ∑ chain ∈ (Finset.Ioi i).powerset, chainTerm X i chain

private def branch {n : Nat} {V : Type*} [AddCommGroup V] [Module Complex V]
    (X : Fin (n + 2) → Fin (n + 2) → Module.End Complex V)
    (γ : Fin (n + 2) → Int) (c : Fin n → Int) (top : V) (B : Int) : V :=
  (List.prod (List.ofFn fun i : Fin (n + 1) =>
    lowerer X i ^ Int.toNat (γ i.castSucc - row c B i))) top

private def firstArg {n : Nat} (γ : Fin (n + 2) → Int) (B : Int) (i : Fin (n + 1)) :
    Int :=
  B - γ i.succ + (i.val : Int)

private def tailArg {n : Nat} (c : Fin n → Int) (B : Int) (j : Fin n) : Int :=
  B - c j + (j.val : Int) + 1

private def raisingFactor {n : Nat} (γ : Fin (n + 2) → Int) (B : Int) : Int :=
  (γ 0 - B) * ∏ i : Fin (n + 1), (firstArg γ B i + 1)

private def cartanFactor {n : Nat} (c : Fin n → Int) (B : Int) : Int :=
  ∏ j : Fin n, (tailArg c B j + 1)

private theorem list_product_apply {I V : Type*} [AddCommGroup V] [Module Complex V]
    (f : I → Module.End Complex V) (top : V) (l : List I) :
    ((l.map f).prod) top = l.foldr (fun i v => f i v) top := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [List.map_cons, List.prod_cons, mul_apply_eq_comp,
      List.foldr_cons, ih]

private theorem lowerer_first_step {n : Nat} {V : Type*} [AddCommGroup V] [Module Complex V]
    (X : Fin (n + 2) → Fin (n + 2) → Module.End Complex V)
    (γ : Fin (n + 2) → Int) (c : Fin n → Int) (top : V) (B : Int) (hB : B < γ 0) :
    lowerer X 0 (branch X γ c top (B + 1)) = branch X γ c top B := by
  have he : (γ 0 - B).toNat = (γ 0 - (B + 1)).toNat + 1 := by omega
  unfold branch
  simp only [List.ofFn_eq_map, List.finRange_succ, List.map_cons, List.map_map,
    List.prod_cons, mul_apply_eq_comp, Fin.castSucc_zero, row, Fin.cases_zero,
    Function.comp_def, Fin.cases_succ, he, pow_succ']

private theorem cartan_product_apply {I V : Type*} [AddCommGroup V] [Module Complex V]
    (f : I → Module.End Complex V) (a : I → Complex) (y : V) (l : List I)
    (h : ∀ j, f j y = a j • y) :
    ((l.map f).prod) y = (l.map a).prod • y := by
  induction l with
  | nil => simp
  | cons j l ih =>
    simp only [List.map_cons, List.prod_cons, mul_apply_eq_comp, ih, map_smul, h,
      smul_smul]
    rw [mul_comm]

private theorem tail_interval (n : Nat) :
    Finset.Ioi (0 : Fin (n + 1)) = Finset.univ.map (Fin.succEmb n) := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [Finset.mem_map]
  · exact iff_of_true (Finset.mem_Ioi.mpr (Fin.succ_pos j))
      (Finset.mem_map.mpr ⟨j, Finset.mem_univ _, rfl⟩)

private theorem lowerer_pairing {n : Nat} {V : Type*} [AddCommGroup V] [Module Complex V]
    (X : Fin (n + 2) → Fin (n + 2) → Module.End Complex V)
    (form : V →ₛₗ[starRingEnd Complex] V →ₗ[Complex] Complex)
    (adj : ∀ (i j : Fin (n + 2)) (x y : V), form (X i j x) y = form x (X j i y))
    (c : Fin n → Int) (B : Int) (x y : V)
    (hx : ∀ j : Fin (n + 1), 0 < j → X (Fin.succ (0 : Fin (n + 1))) j.succ x = 0)
    (hy : ∀ j : Fin (n + 1), X j.succ j.succ y = (row c (B + 1) j : Complex) • y) :
    form x (lowerer X 0 y) =
      (cartanFactor c B : Complex) * form (X (Fin.succ (0 : Fin (n + 1))) 0 x) y := by
  classical
  let I := Finset.Ioi (0 : Fin (n + 1))
  change form x ((∑ chain ∈ I.powerset, chainTerm X 0 chain) y) = _
  rw [LinearMap.sum_apply, map_sum]
  rw [Finset.sum_eq_single (∅ : Finset (Fin (n + 1)))]
  · -- The empty path contributes E_(m,1) after the Cartan factors act on y.
    simp only [chainTerm, Finset.sort_empty, List.map_nil, List.nil_append,
      List.map_cons, List.zipWith_cons_cons, List.zipWith_nil_left, List.prod_cons,
      List.prod_nil, mul_one, Finset.sdiff_empty, mul_apply_eq_comp]
    let a : Fin (n + 1) → Complex := fun j =>
      ((B + 1 : Int) : Complex) - ((row c (B + 1) j : Int) : Complex) + (j.val : Complex)
    have hcartan (j : Fin (n + 1)) : (diagonal X 0 - diagonal X j) y = a j • y := by
      simp only [diagonal, LinearMap.sub_apply, hy, row, Fin.cases_zero,
        Fin.val_zero, Nat.cast_zero, zero_smul, sub_zero, LinearMap.smul_apply,
        one_apply_eq_self, a, sub_smul, add_smul]
      abel
    rw [cartan_product_apply _ a y _ hcartan, map_smul, map_smul,
      ← adj (Fin.succ (0 : Fin (n + 1))) 0 x y]
    change ((I.sort (· ≤ ·)).map a).prod * _ = _
    have hprod : ((I.sort (· ≤ ·)).map a).prod = (cartanFactor c B : Complex) := by
      calc
        ((I.sort (· ≤ ·)).map a).prod = (I.toList.map a).prod :=
          ((I.sort_perm_toList (· ≤ ·)).map a).prod_eq
        _ = ∏ j ∈ I, a j := I.prod_map_toList a
        _ = (cartanFactor c B : Complex) := by
          rw [show I = Finset.univ.map (Fin.succEmb n) from tail_interval n, Finset.prod_map]
          simp only [cartanFactor, Int.cast_prod]
          apply Finset.prod_congr rfl
          intro j _
          change a j.succ = _
          simp only [a, row, Fin.cases_succ, tailArg, Fin.val_succ,
            Int.cast_add, Int.cast_sub, Int.cast_natCast, Nat.cast_add,
            Nat.cast_one]
          ring
    rw [hprod]
  · -- Every nonempty path starts on the left with a root whose adjoint kills x.
    intro chain hchain hne
    have hpath : chain.sort (· ≤ ·) ≠ [] := by
      intro h
      apply hne
      rw [← Finset.sort_toFinset chain (· ≤ ·), h]
      rfl
    cases he : chain.sort (· ≤ ·) with
    | nil => exact (hpath he).elim
    | cons j rest =>
      have hj : 0 < j := Finset.mem_Ioi.mp
        (Finset.mem_powerset.mp hchain ((Finset.mem_sort (r := (· ≤ ·))).mp (he ▸ List.mem_cons_self)))
      simp only [chainTerm, he, List.map_cons, List.cons_append, List.zipWith_cons_cons,
        List.prod_cons, mul_apply_eq_comp]
      rw [← adj (Fin.succ (0 : Fin (n + 1))) j.succ, hx j hj, map_zero]
      rfl
  · exact fun h => (h (Finset.mem_powerset.mpr (Finset.empty_subset _))).elim

private theorem norm_step {n : Nat} {V : Type*} [AddCommGroup V] [Module Complex V]
    (X : Fin (n + 2) → Fin (n + 2) → Module.End Complex V)
    (form : V →ₛₗ[starRingEnd Complex] V →ₗ[Complex] Complex)
    (adj : ∀ (i j : Fin (n + 2)) (x y : V), form (X i j x) y = form x (X j i y))
    (γ : Fin (n + 2) → Int) (c : Fin n → Int) (top : V) (B : Int) (hB : B < γ 0)
    (hx : ∀ j : Fin (n + 1), 0 < j →
      X (Fin.succ (0 : Fin (n + 1))) j.succ (branch X γ c top B) = 0)
    (hy : ∀ j : Fin (n + 1), X j.succ j.succ (branch X γ c top (B + 1)) =
      (row c (B + 1) j : Complex) • (branch X γ c top (B + 1)))
    (hraise : X (Fin.succ (0 : Fin (n + 1))) 0 (branch X γ c top B) =
      (raisingFactor γ B : Complex) • (branch X γ c top (B + 1))) :
    (form (branch X γ c top B) (branch X γ c top B)).re =
      (raisingFactor γ B : Real) * (cartanFactor c B : Real) *
        (form (branch X γ c top (B + 1)) (branch X γ c top (B + 1))).re := by
  have h := lowerer_pairing X form adj c B _ _ hx hy
  rw [lowerer_first_step X γ c top B hB, hraise, map_smulₛₗ] at h
  have hr := congrArg Complex.re h
  rw [← Complex.ofReal_intCast (cartanFactor c B),
    ← Complex.ofReal_intCast (raisingFactor γ B),
    Complex.conj_ofReal] at hr
  simpa only [LinearMap.smul_apply, smul_eq_mul, Complex.re_ofReal_mul, mul_assoc,
    mul_left_comm (cartanFactor c B : Real) (raisingFactor γ B : Real)] using hr


private def factorial (a : Int) : Real := (a.toNat.factorial : Real)

private def denominator {n : Nat} (γ : Fin (n + 2) → Int) (c : Fin n → Int)
    (B : Int) : Real :=
  (∏ i : Fin (n + 1), factorial (firstArg γ B i)) *
    (∏ j : Fin n, factorial (tailArg c B j))

private theorem factorial_pos (a : Int) : 0 < factorial a := by
  unfold factorial
  exact_mod_cast Nat.factorial_pos a.toNat

private theorem factorial_step (a : Int) (ha : 0 ≤ a) :
    factorial (a + 1) = (↑(a + 1) : Real) * factorial a := by
  have hn : (a + 1).toNat = a.toNat + 1 := by omega
  unfold factorial
  rw [hn, Nat.factorial_succ, Nat.cast_mul]
  congr 1
  exact_mod_cast (show ((a.toNat + 1 : Nat) : Int) = a + 1 by omega)

private theorem factorial_product_step {I : Type*} [Fintype I]
    (a : I → Int) (ha : ∀ i, 0 ≤ a i) :
    (∏ i, factorial (a i + 1)) = (∏ i, (↑(a i + 1) : Real)) * ∏ i, factorial (a i) := by
  simp only [factorial_step _ (ha _), Finset.prod_mul_distrib]

private theorem norm_formula {n : Nat}
    (γ : Fin (n + 2) → Int) (c : Fin n → Int)
    (hγ : Antitone γ) (hc : ∀ j : Fin n, c j ≤ γ (Fin.castSucc j.succ))
    (N : Int → Real) (hbase : 0 < N (γ 1))
    (hstep : ∀ B, γ 1 ≤ B → B < γ 0 →
      N B = (raisingFactor γ B : Real) * (cartanFactor c B : Real) * N (B + 1)) :
    ∃ K : Real, 0 < K ∧ ∀ B, γ 1 ≤ B → B ≤ γ 0 →
      N B = K * factorial (γ 0 - B) / denominator γ c B := by
  have hden_pos (B : Int) : 0 < denominator γ c B :=
    mul_pos (Finset.prod_pos (fun i _ => factorial_pos (firstArg γ B i)))
      (Finset.prod_pos (fun j _ => factorial_pos (tailArg c B j)))
  have hfirst (B : Int) (hB : γ 1 ≤ B) (i : Fin (n + 1)) : 0 ≤ firstArg γ B i := by
    have hi : (1 : Fin (n + 2)) ≤ i.succ := by
      rw [Fin.le_iff_val_le_val, Fin.val_one, Fin.val_succ]
      omega
    have := hγ hi
    unfold firstArg
    omega
  have htail (B : Int) (hB : γ 1 ≤ B) (j : Fin n) : 0 ≤ tailArg c B j := by
    have hj : (1 : Fin (n + 2)) ≤ j.succ.castSucc := by
      rw [Fin.le_iff_val_le_val, Fin.val_one, Fin.val_castSucc, Fin.val_succ]
      omega
    have := hγ hj
    have := hc j
    unfold tailArg
    omega
  -- Every factorial in the denominator advances by one at the adjacent row.
  have hden_step (B : Int) (hB : γ 1 ≤ B) :
      denominator γ c (B + 1) =
        (∏ i : Fin (n + 1), (↑(firstArg γ B i + 1) : Real)) *
        (cartanFactor c B : Real) * denominator γ c B := by
    have hf (i : Fin (n + 1)) : firstArg γ (B + 1) i = firstArg γ B i + 1 := by
      unfold firstArg
      omega
    have ht (j : Fin n) : tailArg c (B + 1) j = tailArg c B j + 1 := by
      unfold tailArg
      omega
    unfold denominator
    simp only [hf, ht, factorial_product_step _ (hfirst B hB),
      factorial_product_step _ (htail B hB),
      cartanFactor, Int.cast_prod]
    ring
  let K := N (γ 1) * denominator γ c (γ 1) / factorial (γ 0 - γ 1)
  refine ⟨K, div_pos (mul_pos hbase (hden_pos _)) (factorial_pos _), ?_⟩
  have hprop (t : Nat) : γ 1 + (t : Int) ≤ γ 0 →
      N (γ 1 + (t : Int)) =
        K * factorial (γ 0 - (γ 1 + (t : Int))) / denominator γ c (γ 1 + (t : Int)) := by
    induction t with
    | zero =>
      intro _
      simp only [Nat.cast_zero, add_zero, K]
      field_simp [(hden_pos (γ 1)).ne', (factorial_pos (γ 0 - γ 1)).ne']
    | succ t ih =>
      rw [Nat.cast_succ, ← add_assoc]
      let B := γ 1 + (t : Int)
      change B + 1 ≤ γ 0 → N (B + 1) =
        K * factorial (γ 0 - (B + 1)) / denominator γ c (B + 1)
      intro hBnext
      have hB : γ 1 ≤ B := by dsimp [B]; omega
      have hlt : B < γ 0 := by omega
      have hfac : factorial (γ 0 - B) =
          ((γ 0 - B : Int) : Real) * factorial (γ 0 - (B + 1)) := by
        have he : γ 0 - (B + 1) + 1 = γ 0 - B := by omega
        simpa only [he] using factorial_step (γ 0 - (B + 1)) (by omega)
      let P := (∏ i : Fin (n + 1), (↑(firstArg γ B i + 1) : Real)) *
        (cartanFactor c B : Real)
      have hd : denominator γ c (B + 1) = P * denominator γ c B := hden_step B hB
      have ha : (raisingFactor γ B : Real) * (cartanFactor c B : Real) =
          ((γ 0 - B : Int) : Real) * P := by
        simp only [raisingFactor, Int.cast_mul, Int.cast_prod, P, mul_assoc]
      have hnum : 0 < ((γ 0 - B : Int) : Real) := by exact_mod_cast sub_pos.mpr hlt
      have hprod_first : 0 < ∏ i : Fin (n + 1), (↑(firstArg γ B i + 1) : Real) := by
        apply Finset.prod_pos
        intro i _
        exact_mod_cast (show 0 < firstArg γ B i + 1 by have := hfirst B hB i; omega)
      have hC : 0 < (cartanFactor c B : Real) := by
        simp only [cartanFactor, Int.cast_prod]
        apply Finset.prod_pos
        intro j _
        exact_mod_cast (show 0 < tailArg c B j + 1 by have := htail B hB j; omega)
      have hA : 0 < (raisingFactor γ B : Real) := by
        simpa only [raisingFactor, Int.cast_mul, Int.cast_prod] using mul_pos hnum hprod_first
      have hP : P ≠ 0 := (mul_pos hprod_first hC).ne'
      have hprev : N B = K * factorial (γ 0 - B) / denominator γ c B := ih hlt.le
      apply mul_left_cancel₀ (mul_pos hA hC).ne'
      rw [← hstep B hB hlt, hprev, ha, hfac, hd]
      field_simp [hP, (hden_pos B).ne']
  intro B hlo hhi
  have he : γ 1 + ((B - γ 1).toNat : Int) = B := by omega
  have h := hprop (B - γ 1).toNat (he.symm ▸ hhi)
  simpa only [he] using h

end BranchingSquaredNormDetail

theorem BranchingSquaredNorm : (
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
) :=
((open BranchingSquaredNormDetail in
by
  intro n γ hγ hnonneg c hc axis₀ axis₁ p s S k b a hk
    V _ _ _ ρ hρ hirr form hsym hpos hunit D unit F E H W relabel e
    adj top htop hdiag hhigh last h lowering μ ξB
  -- Xiao (1) and Molev Lemma 2.13 apply to the same literal ordered vectors.
  -- Match the two coordinate permutations and preserve the order in every path.
  have haxis₀ : axis₀ = 0 := rfl
  have haxis₁ : axis₁ = 1 := by
    apply Fin.ext
    exact (Fin.val_one n).symm
  have hrotate (i : Fin (n + 1)) : relabel i.castSucc = i.succ := by
    apply Fin.ext
    change (i.castSucc + axis₁).val = i.succ.val
    rw [haxis₁, Fin.val_add, Fin.val_castSucc, Fin.val_one, Fin.val_succ,
      Nat.mod_eq_of_lt]
    omega
  have hlast : relabel last = 0 := by
    apply Fin.ext
    change (Fin.last (n + 1) + axis₁).val = 0
    rw [haxis₁, Fin.val_add, Fin.val_last, Fin.val_one, Nat.mod_self]
  have haxis (i : Fin (n + 2)) : relabel i = Fin.lastCases 0 Fin.succ i := by
    induction i using Fin.lastCases with
    | last => rw [Fin.lastCases_last]; exact hlast
    | cast i => rw [Fin.lastCases_castSucc]; exact hrotate i
  have hrow (B : Int) (i : Fin (n + 1)) : μ B i = row c B i := by
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · rfl
  have hshift (i : Fin (n + 1)) : h i = diagonal unit i := by
    change unit (relabel i.castSucc) (relabel i.castSucc) - (i.val : Complex) • 1 = _
    rw [hrotate]
    rfl
  have hzip (l r : List (Fin (n + 2))) :
      List.zipWith e l r = List.zipWith unit (l.map relabel) (r.map relabel) :=
    (List.zipWith_map (f := unit)).symm
  have hlower (i : Fin (n + 1)) : lowering i = lowerer unit i := by
    dsimp only [lowering, lowerer]
    rw [Finset.filter_lt_eq_Ioi]
    apply Finset.sum_congr rfl
    intro chain _
    simp only [chainTerm, hzip, List.map_append, List.map_cons, List.map_nil,
      List.map_map, Function.comp_def, hrotate, hlast, hshift]
  have hvector (B : Int) : ξB B = branch unit γ c top B := by
    dsimp only [ξB, branch]
    rw [List.ofFn_eq_map, list_product_apply]
    simp only [hlower, hrow]
  have hunit' (u : Matrix.unitaryGroup (Fin (n + 2)) Complex) (x y : V) :
      form (ρ (Unitary.toUnits u) x) (ρ (Unitary.toUnits u) y) = form x y := by
    apply hunit
    change star ((Unitary.toUnits u : (Matrix (Fin (n + 2)) (Fin (n + 2)) Complex)ˣ) :
      Matrix (Fin (n + 2)) (Fin (n + 2)) Complex) * _ = 1
    rw [Unitary.val_toUnits_apply]
    exact Matrix.mem_unitaryGroup_iff'.mp u.property
  have hk' : 0 ≤ γ 0 - γ 1 - Finset.sum Finset.univ
      (fun j : Fin n => c j - γ j.succ.succ) := by
    change 0 ≤ γ axis₀ - γ axis₁ - Finset.sum Finset.univ
      (fun j : Fin n => c j - γ j.succ.succ) at hk
    simpa only [haxis₀, haxis₁] using hk
  have hfields (B : Int) (hlo : γ 1 ≤ B) (hhi : B ≤ γ 0) :
      branch unit γ c top B ≠ 0 ∧
      (∀ i : Fin (n + 1), unit i.succ i.succ (branch unit γ c top B) =
        (row c B i : Complex) • branch unit γ c top B) ∧
      (∀ i j : Fin (n + 1), i < j → unit i.succ j.succ (branch unit γ c top B) = 0) ∧
      (B < γ 0 → unit 1 0 (branch unit γ c top B) =
        (raisingFactor γ B : Complex) • branch unit γ c top (B + 1)) := by
    have hs := (BranchingRaisingCoefficient n V ρ hρ hirr γ c hγ hnonneg
      (fun j => ⟨(hc j).2, (hc j).1⟩) hk' form (fun x y => hsym.eq y x) hpos hunit' adj top htop
      (fun i => by simpa only [e, haxis] using hdiag i)
      (fun i j hij => by simpa only [e, haxis] using hhigh i j hij)).2.1 B hlo hhi
    refine ⟨hs.1, hs.2.1, hs.2.2.1, ?_⟩
    intro hB
    have hA : raisingFactor γ B = (γ 0 - B) * ∏ i : Fin (n + 1),
        (B - γ i.succ + Int.ofNat i.succ.val) := by
      unfold raisingFactor
      congr 1
      apply Finset.prod_congr rfl
      intro i _
      simp only [firstArg, Fin.val_succ, Int.ofNat_eq_natCast, Int.natCast_succ, add_assoc]
    rw [hA]
    exact hs.2.2.2 hB
  -- Xiao (2) cites Molev Proposition 2.4 for the B-dependent factors.
  -- The adjoint route in docs/research/branching-support/ADJOINT_NORM_ROUTE.md
  -- derives them from Xiao (1) and the ordered lowerers of Molev (2.9)–(2.10).
  -- The first lowerer only changes the first exponent, and its empty-chain
  -- term has Cartan factors evaluated on the target row B+1.
  -- This computes the scale in the endpoint's supplied form and carrier.
  -- https://arxiv.org/pdf/math/0211289v2
  -- https://github.com/Alphabeta-Math/foulkes-parabolic-lean/blob/28c7b0d0a89b0d789460d0dcf6c90b8c47be669d/english/general-branching-overlap.tex#L82-L116
  let N : Int → Real := fun B => (form (branch unit γ c top B) (branch unit γ c top B)).re
  have h01 : (0 : Fin (n + 2)) ≤ 1 := Fin.zero_le _
  have hN : 0 < N (γ 1) := hpos _ (hfields _ le_rfl (hγ h01)).1
  have hstep (B : Int) (hlo : γ 1 ≤ B) (hB : B < γ 0) :
      N B = (raisingFactor γ B : Real) * (cartanFactor c B : Real) * N (B + 1) := by
    have hBnext : B + 1 ≤ γ 0 := by omega
    have hLonext : γ 1 ≤ B + 1 := by omega
    have hBfields := hfields B hlo hB.le
    have hnext := hfields (B + 1) hLonext hBnext
    exact norm_step unit form adj γ c top B hB (fun j hj => hBfields.2.2.1 0 j hj)
      hnext.2.1 (hBfields.2.2.2 hB)
  obtain ⟨K, hK, hformula⟩ := norm_formula γ c hγ (fun j => (hc j).2) N hN hstep
  refine ⟨K, hK, ?_⟩
  intro B hlo hhi
  rw [haxis₁] at hlo
  rw [haxis₀] at hhi
  obtain ⟨hnz, hwt, hhighest, _⟩ := hfields B hlo hhi
  refine ⟨by simpa only [hvector] using hnz, ?_, ?_, ?_⟩
  · intro i
    simpa only [hvector, e, hrotate, hrow] using hwt i
  · intro i j hij
    simpa only [hvector, e, hrotate] using hhighest i j hij
  · simpa only [N, hvector, haxis₀, denominator, factorial, firstArg, tailArg, Int.ofNat_eq_natCast] using
      hformula B hlo hhi
))

#print axioms BranchingSquaredNorm

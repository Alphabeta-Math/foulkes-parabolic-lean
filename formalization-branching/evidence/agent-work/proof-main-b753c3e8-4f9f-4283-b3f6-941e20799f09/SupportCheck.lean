import FoulkesBranching.BranchingRaisingCoefficient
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
  · simp only [chainTerm, Finset.sort_empty, List.map_nil, List.nil_append,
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
  · intro chain hchain hne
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
  have hden_step (B : Int) (hB : γ 1 ≤ B) :
      denominator γ c (B + 1) =
        (∏ i : Fin (n + 1), (↑(firstArg γ B i + 1) : Real)) *
        (cartanFactor c B : Real) * denominator γ c B := by
    have hfirst (i : Fin (n + 1)) : 0 ≤ firstArg γ B i := by
      have hi : (1 : Fin (n + 2)) ≤ i.succ := by
        rw [Fin.le_iff_val_le_val, Fin.val_one, Fin.val_succ]
        omega
      have := hγ hi
      unfold firstArg
      omega
    have htail (j : Fin n) : 0 ≤ tailArg c B j := by
      have hj : (1 : Fin (n + 2)) ≤ j.succ.castSucc := by
        rw [Fin.le_iff_val_le_val, Fin.val_one, Fin.val_castSucc, Fin.val_succ]
        omega
      have := hγ hj
      have := hc j
      unfold tailArg
      omega
    have hf (i : Fin (n + 1)) : firstArg γ (B + 1) i = firstArg γ B i + 1 := by
      unfold firstArg
      omega
    have ht (j : Fin n) : tailArg c (B + 1) j = tailArg c B j + 1 := by
      unfold tailArg
      omega
    unfold denominator
    simp only [hf, ht, factorial_product_step _ hfirst, factorial_product_step _ htail,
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
      have hP : 0 < P := by
        have h := hden_pos (B + 1)
        rw [hd] at h
        exact pos_of_mul_pos_left h (hden_pos B).le
      have ha : (raisingFactor γ B : Real) * (cartanFactor c B : Real) =
          ((γ 0 - B : Int) : Real) * P := by
        simp only [raisingFactor, Int.cast_mul, Int.cast_prod, P, mul_assoc]
      have hnum : 0 < ((γ 0 - B : Int) : Real) := by exact_mod_cast sub_pos.mpr hlt
      have heq := (eq_div_iff (hden_pos B).ne').mp (ih (le_of_lt hlt))
      rw [hstep B hB hlt, ha, hfac] at heq
      apply (eq_div_iff (hden_pos (B + 1)).ne').mpr
      rw [hd]
      apply mul_left_cancel₀ hnum.ne'
      calc
        ((γ 0 - B : Int) : Real) * (N (B + 1) * (P * denominator γ c B)) =
            (((γ 0 - B : Int) : Real) * P * N (B + 1)) * denominator γ c B := by ring
        _ = K * (((γ 0 - B : Int) : Real) * factorial (γ 0 - (B + 1))) := heq
        _ = ((γ 0 - B : Int) : Real) * (K * factorial (γ 0 - (B + 1))) := by ring
  intro B hlo hhi
  have he : γ 1 + ((B - γ 1).toNat : Int) = B := by omega
  have h := hprop (B - γ 1).toNat
  simpa only [he] using h hhi

end BranchingSquaredNormDetail

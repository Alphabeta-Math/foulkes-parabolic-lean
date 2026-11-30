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

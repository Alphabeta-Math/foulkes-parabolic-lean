
namespace BranchingRaisingChecks

attribute [local instance 100] LieRing.ofAssociativeRing
open Module.End
open MolevCapelliEvaluationSupport (MatrixAction LeviHighest lowerer raiser capelli)

section Integration

variable {n : Nat} {V : Type*} [AddCommGroup V] [Module Complex V]

private abbrev rotate (D : MatrixAction n V) : MatrixAction n V :=
  D.comp (Matrix.reindexLieEquiv (finRotate (n + 2))).toLieHom

private theorem rotate_castSucc (i : Fin (n + 1)) :
    finRotate (n + 2) i.castSucc = i.succ := by
  rw [finRotate_of_lt (show i.castSucc.val < n + 1 from i.isLt)]
  rfl

private theorem rotate_axis (i : Fin (n + 2)) :
    finRotate (n + 2) i = Fin.lastCases 0 Fin.succ i := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [Fin.lastCases_last, finRotate_last]
  · rw [Fin.lastCases_castSucc, rotate_castSucc]

private theorem rotate_root (D : MatrixAction n V) (i j : Fin (n + 2)) :
    root (rotate D) i j = root D (finRotate (n + 2) i) (finRotate (n + 2) j) := by
  change D (Matrix.reindexLieEquiv (finRotate (n + 2)) (Matrix.single i j 1)) = _
  rw [Matrix.reindexLieEquiv_apply, Matrix.reindex_apply, Matrix.submatrix_single_equiv]
  rfl

private theorem rotate_levi_root (D : MatrixAction n V) (i j : Fin (n + 1)) :
    root (rotate D) i.castSucc j.castSucc = root D i.succ j.succ := by
  rw [rotate_root, rotate_castSucc, rotate_castSucc]

private noncomputable def rotatedLowerer (D : MatrixAction n V) (i : Fin (n + 1)) :
    Module.End Complex V :=
  ∑ S ∈ (Finset.Ioi i).powerset,
    let path := S.sort
    let shift : Fin (n + 1) → Module.End Complex V := fun j =>
      root D j.succ j.succ - (j.val : Complex) • 1
    (List.zipWith (root D) (path.map Fin.succ ++ [0]) ((i :: path).map Fin.succ)).prod *
      (((Finset.Ioi i \ S).sort).map (fun j => shift i - shift j)).prod

-- Xiao (1) uses the cyclic order on the actual matrix action. Transport
-- each root and right Cartan factor, preserving Molev's ordered word (2.10).
private theorem lowerer_rotate (D : MatrixAction n V) (i : Fin (n + 1)) :
    lowerer (rotate D) i = rotatedLowerer D i := by
  unfold lowerer rotatedLowerer
  apply Finset.sum_congr rfl
  intro S _
  dsimp only
  have hr : MolevCapelliEvaluationSupport.root (rotate D) =
      fun a b => root D (finRotate (n + 2) a) (finRotate (n + 2) b) :=
    funext fun a => funext fun b => rotate_root D a b
  simp only [MolevCapelliEvaluationSupport.shift, hr]
  congr 1
  · have hleft : List.map (finRotate (n + 2))
        (S.sort.map Fin.castSucc ++ [Fin.last (n + 1)]) = S.sort.map Fin.succ ++ [0] := by
      simp only [List.map_append, List.map_map, List.map_cons, List.map_nil, finRotate_last]
      rw [show (finRotate (n + 2)) ∘ Fin.castSucc = Fin.succ from funext rotate_castSucc]
    have hright : List.map (finRotate (n + 2))
        ((i :: S.sort).map Fin.castSucc) = (i :: S.sort).map Fin.succ := by
      rw [List.map_map, show (finRotate (n + 2)) ∘ Fin.castSucc = Fin.succ from
        funext rotate_castSucc]
    rw [← hleft, ← hright, List.zipWith_map]
  · apply congrArg List.prod
    apply List.map_congr_left
    intro j _
    change root (rotate D) i.castSucc i.castSucc - (i.val : Complex) • 1 -
      (root (rotate D) j.castSucc j.castSucc - (j.val : Complex) • 1) = _
    rw [rotate_levi_root, rotate_levi_root]

private theorem raiser_zero (D : MatrixAction n V) :
    raiser (rotate D) 0 = root D 1 0 := by
  have h : Finset.Iio (0 : Fin (n + 1)) = ∅ := by
    change Finset.Iio (⊥ : Fin (n + 1)) = ∅
    exact Finset.Iio_bot
  simp only [raiser, h, Finset.powerset_empty, Finset.sum_singleton, Finset.empty_sdiff,
    Finset.sort_empty, List.reverse_nil, List.map_nil, List.map_cons, List.nil_append,
    List.zipWith_cons_cons, List.zipWith_nil_left, List.prod_cons, List.prod_nil, mul_one]
  exact (rotate_root D (0 : Fin (n + 1)).castSucc (Fin.last (n + 1))).trans
    (by rw [rotate_castSucc, finRotate_last]; rfl)

-- The determinant's scalar-action hypothesis is cyclicity for all the
-- rotated matrix units. The units span the matrices, and the rational
-- representation's invariant-subspace criterion gives cyclicity from
-- group irreducibility and the specified nonzero top.
private theorem cyclic_units
    (ρ : Representation Complex (Matrix.GeneralLinearGroup (Fin (n + 2)) Complex) V)
    (hρ : TauCeti.IsRationalRep ρ) (hirr : ρ.IsIrreducible) (top : V) (htop : top ≠ 0)
    (U : Submodule Complex V) (hU : top ∈ U)
    (hstable : ∀ i j (v : V), v ∈ U → root (rotate hρ.differential) i j v ∈ U) :
    U = ⊤ := by
  let _ := hirr
  have hall (X : Matrix (Fin (n + 2)) (Fin (n + 2)) Complex) (v : V) (hv : v ∈ U) :
      rotate hρ.differential X v ∈ U := by
    have hsingle (i j : Fin (n + 2)) (a : Complex) :
        Matrix.single i j a = a • Matrix.single i j 1 := by
      rw [Matrix.smul_single, smul_eq_mul, mul_one]
    rw [Matrix.matrix_eq_sum_single X]
    simp only [map_sum, LinearMap.sum_apply]
    refine U.sum_mem (fun i _ => U.sum_mem (fun j _ => ?_))
    rw [hsingle i j (X i j), map_smul, LinearMap.smul_apply]
    exact U.smul_mem _ (hstable i j v hv)
  have hInv : U ∈ ρ.invtSubmodule :=
    (hρ.mem_invtSubmodule_iff_forall_mem_invtSubmodule_differential U).mpr (by
      intro X v hv
      obtain ⟨Y, rfl⟩ := (Matrix.reindexLieEquiv (R := Complex) (finRotate (n + 2))).surjective X
      exact hall Y v hv)
  let S : Subrepresentation ρ :=
    ⟨U, fun g _ hv => ((Representation.mem_invtSubmodule (ρ := ρ)).mp hInv) g hv⟩
  rcases IsSimpleOrder.eq_bot_or_eq_top S with h | h
  · have h' : U = ⊥ := congrArg Subrepresentation.toSubmodule h
    exact (htop (by simpa [h'] using hU)).elim
  · exact congrArg Subrepresentation.toSubmodule h

private def CapelliActs (D : MatrixAction n V) (γ : Fin (n + 2) → Int) : Prop :=
  ∀ (u : Complex) (v : V), capelli D u v =
    (∏ j : Fin (n + 2), (u + (γ j : Complex) - (j.val : Complex))) • v

-- Molev (2.25) evaluates the determinant on the pre-lowering vector.
-- Its i-th weight is t+1, so the scalar substitution is i−t. Each
-- factor changes sign and the two determinant signs leave one minus.
private theorem raise_after_lower (D : MatrixAction n V) (γ : Fin (n + 2) → Int)
    (hcap : CapelliActs D γ) (μ : Fin (n + 1) → Int) (v : V)
    (hanti : Antitone μ) (hv : LeviHighest D μ v)
    (i : Fin (n + 1)) (t : Int) (ht : μ i = t + 1) :
    raiser D i (lowerer D i v) =
      ((-(∏ j : Fin (n + 2), (t - (i.val : Int) - (γ j - (j.val : Int)))) : Int) :
        Complex) • v := by
  let f : Fin (n + 2) → Complex := fun j =>
    (t : Complex) - (i.val : Complex) - ((γ j : Complex) - (j.val : Complex))
  have he := MolevCapelliRaiseLowerEvaluation D μ v hanti hv i
  rw [hcap] at he
  have hfactor (j : Fin (n + 2)) :
      1 - ((μ i : Complex) - (i.val : Complex)) + (γ j : Complex) - (j.val : Complex) =
        - f j := by
    simp only [ht, Int.cast_add, Int.cast_one, f]
    ring
  simp only [hfactor, Finset.prod_neg, Finset.card_univ, Fintype.card_fin] at he
  have hsign : (-1 : Complex) ^ (n + 2) = (-1 : Complex) ^ (n + 1) * (-1) :=
    pow_succ _ _
  rw [hsign, mul_assoc, neg_one_mul, mul_smul] at he
  have hne : (-1 : Complex) ^ (n + 1) ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  have he' := (smul_right_injective V hne) he.symm
  convert he' using 2
  push_cast
  rfl

private def Interlaces (γ : Fin (n + 2) → Int) (μ : Fin (n + 1) → Int) : Prop :=
  ∀ i, γ i.succ ≤ μ i ∧ μ i ≤ γ i.castSucc

private theorem interlaces_antitone {γ : Fin (n + 2) → Int} (hγ : Antitone γ)
    {μ : Fin (n + 1) → Int} (hμ : Interlaces γ μ) : Antitone μ := by
  intro a b hab
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · have hidx : a.succ ≤ b.castSucc := hlt
    exact (hμ b).2.trans ((hγ hidx).trans (hμ a).1)

private def decrease (μ : Fin (n + 1) → Int) (i : Fin (n + 1)) (q : Nat) :
    Fin (n + 1) → Int := fun j => μ j - if j = i then (q : Int) else 0

private def BranchState (D : MatrixAction n V) (γ : Fin (n + 2) → Int)
    (μ : Fin (n + 1) → Int) (v : V) : Prop :=
  LeviHighest (rotate D) μ v ∧ v ≠ 0 ∧ (μ 0 = γ 0 → root D 1 0 v = 0)

-- Molev's Lemmas 2.5 and 2.6 give the highest vector and nonvanishing.
-- We prove nonvanishing at each step using (2.25) in reverse, so the
-- interlacing bounds are available at precisely the point they are needed.
private theorem lower_once (D : MatrixAction n V) (γ : Fin (n + 2) → Int)
    (hγ : Antitone γ) (hcap : CapelliActs (rotate D) γ)
    (μ : Fin (n + 1) → Int) (v : V) (hμ : Interlaces γ μ)
    (hv : BranchState D γ μ v) (i : Fin (n + 1)) (hlo : γ i.succ ≤ μ i - 1) :
    BranchState D γ (decrease μ i 1) (rotatedLowerer D i v) := by
  rcases hv with ⟨⟨hdiag, hpos⟩, hne, hmax⟩
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro a
    simp only [rotate_levi_root] at hdiag ⊢
    have hw := lowering_weight D a.succ i
    change root D a.succ a.succ * rotatedLowerer D i -
      rotatedLowerer D i * root D a.succ a.succ =
        (delta a.succ 0 - delta a.succ i.succ) • rotatedLowerer D i at hw
    have h := weighted_apply hw (hdiag a)
    have hweight : delta a.succ 0 - delta a.succ i.succ + (μ a : Complex) =
        (decrease μ i 1 a : Complex) := by
      by_cases e : a = i
      · subst a
        simp only [decrease, ite_true, Int.natCast_one, Int.cast_sub, Int.cast_one, delta,
          ite_eq_right (Fin.succ_ne_zero i), zero_sub]
        ring
      · simp [delta, decrease, e, Fin.succ_ne_zero]
    rwa [hweight] at h
  · intro a b hab
    rw [← lowerer_rotate]
    exact MolevNormalizedLowererHighestness (rotate D) μ v ⟨hdiag, hpos⟩ i a b hab
  · intro hzero
    have ht : μ i = (μ i - 1) + 1 := by omega
    have h := raise_after_lower (rotate D) γ hcap μ v (interlaces_antitone hγ hμ)
      ⟨hdiag, hpos⟩ i (μ i - 1) ht
    have hhi : μ i - 1 < γ i.castSucc := by have := (hμ i).2; omega
    have hscalar : ((-(∏ j : Fin (n + 2),
        (μ i - 1 - (i.val : Int) - (γ j - (j.val : Int)))) : Int) : Complex) ≠ 0 := by
      exact_mod_cast raising_scalar_ne_zero γ hγ i (μ i - 1) hlo hhi
    rw [lowerer_rotate, hzero, map_zero] at h
    exact (smul_ne_zero hscalar hne) h.symm
  · -- At the top first coordinate no step can have lowered index 0.
    -- For every tail step, the first raiser commutes on the preceding
    -- highest vector by the first-index instance of Molev (2.19).
    intro h
    have hi : i ≠ 0 := by
      rintro rfl
      have hu := (hμ 0).2
      change μ 0 ≤ γ 0 at hu
      simp [decrease] at h
      omega
    have hvmax : μ 0 = γ 0 := by simpa [decrease, Ne.symm hi] using h
    have hd (j : Fin (n + 1)) : root D j.succ j.succ v = (μ j : Complex) • v := by
      rw [← rotate_levi_root]
      exact hdiag j
    have hp (j : Fin (n + 1)) (hj : j ≠ 0) : root D 1 j.succ v = 0 := by
      have hjpos : (0 : Fin (n + 1)) < j := lt_of_le_of_ne (Fin.zero_le _) hj.symm
      exact (rotate_levi_root D 0 j).symm ▸ hpos 0 j hjpos
    have hcomm := first_raise_lowering_tail D i hi v (fun j => (μ j : Complex)) hd hp
    change root D 1 0 (rotatedLowerer D i v) = rotatedLowerer D i (root D 1 0 v) at hcomm
    rw [hcomm, hmax hvmax, map_zero]

private theorem lower_power (D : MatrixAction n V) (γ : Fin (n + 2) → Int)
    (hγ : Antitone γ) (hcap : CapelliActs (rotate D) γ)
    (μ : Fin (n + 1) → Int) (v : V) (hμ : Interlaces γ μ)
    (hv : BranchState D γ μ v) (i : Fin (n + 1)) (q : Nat)
    (hlo : γ i.succ ≤ μ i - (q : Int)) :
    BranchState D γ (decrease μ i q) ((rotatedLowerer D i ^ q) v) := by
  induction q with
  | zero =>
    have hzero : decrease μ i 0 = μ := by
      funext j
      by_cases e : j = i <;> simp [decrease, e]
    simpa only [hzero, pow_zero, one_apply_eq_self] using hv
  | succ q ih =>
    have hcast : ((q + 1 : Nat) : Int) = (q : Int) + 1 := by simp
    have hrow : Interlaces γ (decrease μ i q) := by
      intro j
      by_cases e : j = i
      · subst j
        have hu := (hμ i).2
        simp only [decrease, ite_true]
        omega
      · simpa [decrease, e] using hμ j
    have hsteps : decrease (decrease μ i q) i 1 = decrease μ i (q + 1) := by
      funext j
      by_cases e : j = i <;> simp [decrease, e, sub_sub]
    have hnext := lower_once D γ hγ hcap (decrease μ i q) ((rotatedLowerer D i ^ q) v)
      hrow (ih (by omega)) i (by simp only [decrease, ite_true]; omega)
    rw [hsteps] at hnext
    simpa only [pow_succ', mul_apply_eq_comp] using hnext

-- Molev (2.27) multiplies in increasing order, so the proof processes
-- the suffix before the next factor. Only the processed coordinates
-- have moved from γ to the requested Levi row.
private theorem lower_list (D : MatrixAction n V) (γ : Fin (n + 2) → Int)
    (hγ : Antitone γ) (hcap : CapelliActs (rotate D) γ)
    (μ : Fin (n + 1) → Int) (hμ : Interlaces γ μ) (top : V)
    (htop : BranchState D γ (fun i => γ i.castSucc) top)
    (l : List (Fin (n + 1))) (hl : l.Nodup) :
    BranchState D γ (fun j => if j ∈ l then μ j else γ j.castSucc)
      ((l.map (fun i => rotatedLowerer D i ^ (γ i.castSucc - μ i).toNat)).prod top) := by
  induction l with
  | nil => simpa [one_apply] using htop
  | cons i l ih =>
    have hi := (List.nodup_cons.mp hl).1
    let ν : Fin (n + 1) → Int := fun j => if j ∈ l then μ j else γ j.castSucc
    let q := (γ i.castSucc - μ i).toNat
    have hq : (q : Int) = γ i.castSucc - μ i :=
      Int.toNat_of_nonneg (sub_nonneg.mpr (hμ i).2)
    have hν : Interlaces γ ν := by
      intro j
      by_cases hj : j ∈ l
      · simpa [ν, hj] using hμ j
      · simpa [ν, hj] using hγ (show j.castSucc ≤ j.succ from Nat.le_succ j.val)
    have hiweight : ν i = γ i.castSucc := ite_eq_right hi
    have hlow : γ i.succ ≤ ν i - (q : Int) := by
      rw [hiweight, hq, sub_sub_cancel]
      exact (hμ i).1
    have hstep := lower_power D γ hγ hcap ν _ hν (ih (List.nodup_cons.mp hl).2) i q hlow
    have hnew : decrease ν i q = fun j => if j ∈ i :: l then μ j else γ j.castSucc := by
      funext j
      by_cases e : j = i
      · subst j
        simp [decrease, hiweight, hq]
      · simp [decrease, ν, e]
    rw [hnew] at hstep
    simpa only [List.map_cons, List.prod_cons, mul_apply_eq_comp, q] using hstep

private theorem lower_word (D : MatrixAction n V) (γ : Fin (n + 2) → Int)
    (hγ : Antitone γ) (hcap : CapelliActs (rotate D) γ)
    (μ : Fin (n + 1) → Int) (hμ : Interlaces γ μ) (top : V)
    (htop : BranchState D γ (fun i => γ i.castSucc) top) :
    BranchState D γ μ
      ((List.ofFn (fun i => rotatedLowerer D i ^ (γ i.castSucc - μ i).toNat)).prod top) := by
  simpa only [List.mem_finRange, ite_true, ← List.ofFn_eq_map] using
    lower_list D γ hγ hcap μ hμ top htop (List.finRange (n + 1)) (List.nodup_finRange _)

end Integration

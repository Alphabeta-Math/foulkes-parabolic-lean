import TauCeti.RepresentationTheory.Symmetric.FrobeniusCharacteristic
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Bialternant
import TauCeti.RepresentationTheory.Induction.Permutation
import TauCeti.RepresentationTheory.Induction.FiniteDimensional.Adjunction
import TauCeti.GroupTheory.Perm.WreathProduct.Basic

set_option maxHeartbeats 2000000

/-
Alphabeta Math's column antisymmetrizer definition (lines 33–57) uses labels
in [1,n]. The proof constructs the order isomorphism i ↦ i - 1 and transports
both strict inequalities in an inversion pair. Mathlib's ordered-pair product
on Fin m gives one factor of -1 at each inversion. A permutation is injective,
so an increasing pair of labels cannot have equal images. The cardinality
of the mapped filter and invariance of sign under transport give the interval
formula. The empty label case uses the identity branch of step 3.1 of
Alphabeta Math's “Sign is a homomorphism”; label bounds give emptiness
directly, and the sign homomorphism sends the identity to 1.

Steps 3.1 and 4.1 of Alphabeta Math's “Polytabloid covariance and column sign”
give the left action and span stability. TauCeti realizes tabloids as left
translates of cosets of the shape's Young subgroup. Its relabelling theorem
and the permutation representation on the coset basis give the required
action. The signed column sum acts on the tabloid basis vector via the
group-algebra action. TauCeti's subrepresentation packages stability of the
span under relabelling, and the diagram cardinality identifies its acting
group with the permutations of Fin n.

Step 1.1 of Alphabeta Math's “Leading tabloid coefficient of a standard
polytabloid” uses the trivial row and column subgroup intersection. This
part applies to every tableau because rows and columns identify cells.
Equality of two column translates puts their quotient in both subgroups.
Consequently only the identity contributes to the original tabloid
coefficient, which is 1, and the polytabloid is nonzero over ℂ.
For n = 0, the proof uses the relabelling argument from step 5.1 of
“Polytabloid covariance and column sign.” A tableau exists and all label
permutations are trivial, so there is just one tableau. The trivial column
group gives the identity in the group algebra and the bare tabloid. The
span of that nonzero vector is identified with ℂ by its coordinate map.

The reviewed value uses the direct complex span, as the coordinator's
route specifies. The consumer statements specify TauCeti.spechtModuleℂ,
obtained by scalar extension of the rational polytabloid span.

The literature correction in Section 5 of Ian Xiao's article concerns the
NSF copy of Dörfler–Ikenmeyer–Panova (18 March 2020).
https://par.nsf.gov/servlets/purl/10173796
Proposition 4.5 (PDF p. 10) uses [a]_q for a repeated third-weight-one
monomial, whose second-weight contribution is ∑_{j=0}^{a-1} q^(2j).
Proposition 4.8 (PDF p. 12) propagates the individual coefficient error.
For a = b = 4 and shape (11,3,2), the counts in Lemma 3 order give
14 - 9 - 10 + 4 + 5 - 3 = 1, and the printed individual formula gives 3.
The article uses the corrected weight count. This definition uses the
polytabloid construction and the inversion sign.
-/

noncomputable def ComplexSpechtModule : (
(n : Nat) → (shape : Nat.Partition n) →
  let D := YoungDiagram.ofPartition shape
  let G := Equiv.Perm (Fin D.card)
  let T := TauCeti.YoungTableau D
  let L := Set.Icc (1 : Nat) n
  let inversions {A : Type} [Fintype A] [LinearOrder A] (σ : Equiv.Perm A) :=
    Finset.univ.filter (fun p : A × A => p.1 < p.2 ∧ σ p.2 < σ p.1)
  let M := TauCeti.permutationModule (R := Complex) (TauCeti.shapePartition D)
  let B := G ⧸ TauCeti.youngSubgroup (TauCeti.shapePartition D)
  letI _decCol (t : T) : DecidablePred (fun g : G => g ∈ TauCeti.YoungTableau.colSubgroup t) :=
    Classical.decPred _
  Σ V : FDRep Complex (Equiv.Perm (Fin n)),
  Σ S : Subrepresentation M.ρ,
  Σ κ : T → MonoidAlgebra Complex G,
  Σ e : T → M.V,
  { ι : L ≃o Fin n //
    (∀ i : L, (ι i).val = i.val - 1) ∧
    (∀ σ : Equiv.Perm L,
      (inversions σ).map (ι.toEquiv.prodCongr ι.toEquiv).toEmbedding =
        inversions (ι.toEquiv.permCongr σ)) ∧
    (∀ σ : Equiv.Perm L,
      Equiv.Perm.sign (ι.toEquiv.permCongr σ) =
        Equiv.Perm.sign σ ∧
      Equiv.Perm.sign σ = (-1 : Intˣ) ^ (inversions σ).card) ∧
    (∀ σ : G, Equiv.Perm.sign σ = (-1 : Intˣ) ^ (inversions σ).card) ∧
    (∀ (σ : G) (t : T),
      TauCeti.YoungTableau.tabloid (TauCeti.YoungTableau.relabel σ t) =
        σ • TauCeti.YoungTableau.tabloid t) ∧
    (∀ (σ : G) (b : B),
      M.ρ σ (MonoidAlgebra.single b (1 : Complex)) =
        MonoidAlgebra.single (σ • b) (1 : Complex)) ∧
    (∀ t : T, κ t =
      Finset.sum Finset.univ (fun γ : TauCeti.YoungTableau.colSubgroup t =>
        ((Equiv.Perm.sign (γ : G) : Int) : Complex) • MonoidAlgebra.of Complex G (γ : G))) ∧
    (∀ t : T, e t =
      M.ρ.asAlgebraHom (κ t) (MonoidAlgebra.single (TauCeti.YoungTableau.tabloid t) 1)) ∧
    S.toSubmodule = Submodule.span Complex (Set.range e) ∧
    V = FDRep.of (S.toRepresentation.comp
      (finCongr (YoungDiagram.card_ofPartition shape).symm).permCongrHom.toMonoidHom) ∧
    (∀ t : T, TauCeti.YoungTableau.colSubgroup t ⊓ TauCeti.YoungTableau.rowSubgroup t = ⊥) ∧
    (∀ t : T, Function.Injective (fun γ : TauCeti.YoungTableau.colSubgroup t =>
      (γ : G) • TauCeti.YoungTableau.tabloid t)) ∧
    (∀ t : T, (MonoidAlgebra.coeff (e t) (TauCeti.YoungTableau.tabloid t) : Complex) = 1) ∧
    (∀ t : T, e t ≠ 0) ∧
    (n = 0 →
      (∀ σ : Equiv.Perm L, σ = 1 ∧ Equiv.Perm.sign σ = 1) ∧
      (∀ σ : Equiv.Perm (Fin n), σ = 1 ∧ Equiv.Perm.sign σ = 1) ∧
      (∃ t₀ : T, ∀ t : T, t = t₀) ∧
      (∀ t : T, TauCeti.YoungTableau.colSubgroup t = ⊥ ∧ κ t = 1 ∧
        e t = MonoidAlgebra.single (TauCeti.YoungTableau.tabloid t) (1 : Complex)) ∧
      Nonempty (S.toSubmodule ≃ₗ[Complex] Complex)) }
) :=
(fun n shape => by
  classical
  let D := YoungDiagram.ofPartition shape
  let G := Equiv.Perm (Fin D.card)
  let T := TauCeti.YoungTableau D
  let L := Set.Icc (1 : Nat) n
  let M := TauCeti.permutationModule (R := Complex) (TauCeti.shapePartition D)
  let inversions {A : Type} [Fintype A] [LinearOrder A] (σ : Equiv.Perm A) :=
    Finset.univ.filter (fun p : A × A => p.1 < p.2 ∧ σ p.2 < σ p.1)
  let ι : L ≃o Fin n := {
    toEquiv := {
      toFun := fun i => ⟨i.val - 1, by
        have hi : 1 ≤ i.val ∧ i.val ≤ n := i.property
        omega⟩
      invFun := fun j => ⟨j.val + 1, by
        change 1 ≤ j.val + 1 ∧ j.val + 1 ≤ n
        have hj := j.isLt
        omega⟩
      left_inv := fun i => Subtype.ext (by
        change i.val - 1 + 1 = i.val
        have hi : 1 ≤ i.val ∧ i.val ≤ n := i.property
        omega)
      right_inv := fun j => Fin.ext (by simp) }
    map_rel_iff' := by
      intro i j
      change i.val - 1 ≤ j.val - 1 ↔ i.val ≤ j.val
      have hi : 1 ≤ i.val ∧ i.val ≤ n := i.property
      have hj : 1 ≤ j.val ∧ j.val ≤ n := j.property
      omega }
  have inversionMap (σ : Equiv.Perm L) :
      (inversions σ).map (ι.toEquiv.prodCongr ι.toEquiv).toEmbedding =
        inversions (ι.toEquiv.permCongr σ) := by
    apply Finset.ext
    intro p
    obtain ⟨⟨i, j⟩, rfl⟩ := (ι.toEquiv.prodCongr ι.toEquiv).surjective p
    simp [inversions, Finset.mem_map_equiv, Equiv.permCongr_apply, ι.lt_iff_lt]
  have signInversions (m : Nat) (σ : Equiv.Perm (Fin m)) :
      Equiv.Perm.sign σ = (-1 : Intˣ) ^ (inversions σ).card := by
    have upperSet (i : Fin m) :
        Finset.Ioi i = Finset.univ.filter (fun j => i < j) := by
      ext j
      simp
    have signProduct :
        Finset.prod Finset.univ (fun i : Fin m =>
          Finset.prod (Finset.Ioi i) (fun j => if σ i < σ j then (1 : Intˣ) else -1)) =
        Finset.prod (Finset.univ.filter (fun p : Fin m × Fin m => p.1 < p.2))
          (fun p => if σ p.1 < σ p.2 then (1 : Intˣ) else -1) := by
      rw [Finset.prod_filter, Fintype.prod_prod_type]
      exact Finset.prod_congr rfl (fun i _ => by rw [upperSet i, Finset.prod_filter])
    have signFilter :
        (Finset.univ.filter (fun p : Fin m × Fin m => p.1 < p.2)).filter
          (fun p => ¬ σ p.1 < σ p.2) = inversions σ := by
      rw [Finset.filter_filter]
      refine Finset.filter_congr (fun p _ => ?_)
      constructor
      · rintro ⟨hlt, hnot⟩
        have hne : σ p.1 ≠ σ p.2 := fun h => (ne_of_lt hlt) (σ.injective h)
        exact ⟨hlt, lt_of_le_of_ne (not_lt.mp hnot) (Ne.symm hne)⟩
      · rintro ⟨hlt, hgt⟩
        exact ⟨hlt, not_lt.mpr (le_of_lt hgt)⟩
    rw [Equiv.Perm.sign_eq_prod_prod_Ioi, signProduct, Finset.prod_ite]
    simp only [Finset.prod_const_one, Finset.prod_const, one_mul]
    rw [signFilter]
  let κ : T → MonoidAlgebra Complex G :=
    TauCeti.YoungTableau.columnAntisymmetrizer (R := Complex)
  let e := TauCeti.YoungTableau.polytabloid (R := Complex) (μ := D)
  let S := TauCeti.spechtSubrepresentation (R := Complex) D
  let V := TauCeti.spechtModule (R := Complex) shape
  have eCoeff (t : T) : MonoidAlgebra.coeff (e t) (TauCeti.YoungTableau.tabloid t) = 1 :=
    TauCeti.YoungTableau.polytabloid_coeff_tabloid (R := Complex) t
  have eNonzero (t : T) : e t ≠ 0 :=
    TauCeti.YoungTableau.polytabloid_ne_zero (R := Complex) t
  refine ⟨V, S, κ, e, ι, fun _ => rfl, inversionMap, ?_,
    signInversions D.card, TauCeti.YoungTableau.tabloid_relabel,
    ?_, ?_, TauCeti.YoungTableau.polytabloid_def, TauCeti.spechtSubrepresentation_toSubmodule D,
    rfl, ?_, TauCeti.YoungTableau.smul_tabloid_injective, eCoeff, eNonzero, ?_⟩
  · intro σ
    refine ⟨Equiv.Perm.sign_permCongr ι.toEquiv σ, ?_⟩
    rw [← Equiv.Perm.sign_permCongr ι.toEquiv σ, signInversions n,
      ← inversionMap σ, Finset.card_map]
  · intro σ b
    exact Representation.ofMulAction_single σ b (1 : Complex)
  · intro t
    exact TauCeti.YoungTableau.columnAntisymmetrizer_def (R := Complex) t
  · intro t
    rw [inf_comm]
    exact TauCeti.YoungTableau.rowSubgroup_inf_colSubgroup_eq_bot t
  · intro hn
    have allPerm (σ : G) : σ = 1 := by
      apply Equiv.ext
      intro i
      have hc : D.card = n := YoungDiagram.card_ofPartition shape
      have hi := i.isLt
      omega
    have sameTableau (t u : T) : t = u := by
      obtain ⟨σ, hσ⟩ := TauCeti.YoungTableau.exists_relabel_eq t u
      simpa only [allPerm σ, TauCeti.YoungTableau.relabel_one] using hσ
    obtain ⟨t₀⟩ := TauCeti.YoungTableau.nonempty D
    refine ⟨?_, ?_, ⟨t₀, fun t => sameTableau t t₀⟩, ?_, ?_⟩
    · intro σ
      have hs : σ = 1 := by
        apply Equiv.ext
        intro i
        have hi : 1 ≤ i.val ∧ i.val ≤ n := i.property
        omega
      exact ⟨hs, by rw [hs, map_one]⟩
    · intro σ
      have hs : σ = 1 := by
        apply Equiv.ext
        intro i
        have hi := i.isLt
        omega
      exact ⟨hs, by rw [hs, map_one]⟩
    · intro t
      have hcol : TauCeti.YoungTableau.colSubgroup t = ⊥ := by
        apply le_antisymm _ bot_le
        intro σ _
        exact Subgroup.mem_bot.mpr (allPerm σ)
      exact ⟨hcol, TauCeti.YoungTableau.columnAntisymmetrizer_eq_one (R := Complex) t hcol,
        TauCeti.YoungTableau.polytabloid_eq_single_of_colSubgroup_eq_bot (R := Complex) t hcol⟩
    · let _ : Nonempty T := ⟨t₀⟩
      have hrange : Set.range e = {e t₀} :=
        Set.range_eq_singleton (fun t => congrArg e (sameTableau t t₀))
      have hspan : S.toSubmodule = Submodule.span Complex {e t₀} :=
        (TauCeti.spechtSubrepresentation_toSubmodule (R := Complex) D).trans
          (congrArg (Submodule.span Complex) hrange)
      exact ⟨(LinearEquiv.ofEq _ _ hspan).trans
        (LinearEquiv.coord Complex M.V (e t₀) (eNonzero t₀))⟩)

#print axioms ComplexSpechtModule

import TauCeti.RepresentationTheory.Symmetric.FrobeniusCharacteristic
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Bialternant
import TauCeti.RepresentationTheory.Induction.Permutation
import TauCeti.RepresentationTheory.Induction.FiniteDimensional.Adjunction
import TauCeti.GroupTheory.Perm.WreathProduct.Basic
import FoulkesThreeRow.FoulkesPermutationModule

set_option maxHeartbeats 2000000

-- The finite-fibre matching and multiset enumeration follow TauCeti's
-- Data/Fintype/Fiber.lean (b2350004c40546f72a9ed4f47921b94b9517174e).
-- These local versions use the finite types and multisets already in scope.
private theorem foulkesMultisetPerm {X S : Type} [Fintype X] {f g : X → S}
    (h : Finset.univ.val.map f = Finset.univ.val.map g) :
    ∃ p : Equiv.Perm X, ∀ x, g (p x) = f x := by
  classical
  have hcard (s : S) : Fintype.card {x // f x = s} = Fintype.card {x // g x = s} := by
    have hc := congrArg (Multiset.count s) h
    rw [Multiset.count_map, Multiset.count_map, ← Finset.filter_val, ← Finset.filter_val,
      ← Finset.card_def, ← Finset.card_def] at hc
    simpa only [Fintype.card_subtype, eq_comm (a := s)] using hc
  let e (s : S) := Fintype.equivOfCardEq (hcard s)
  let p := (Equiv.sigmaFiberEquiv f).symm.trans
    ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv g))
  exact ⟨p, fun x => (e (f x) ⟨x, rfl⟩).property⟩

private theorem foulkesEnumerateMultiset {X S : Type} [Fintype X]
    (m : Multiset S) (h : m.card = Fintype.card X) :
    ∃ f : X → S, Finset.univ.val.map f = m := by
  classical
  let e : X ≃ m := Fintype.equivOfCardEq (by simp [h])
  exact ⟨(fun x : m => (x : S)) ∘ e, by
    rw [← Multiset.map_map, Multiset.map_univ_val_equiv, Multiset.map_univ_coe]⟩

private def foulkesSymOfFn {S : Type} {n : Nat} (f : Fin n → S) : Sym S n :=
  ⟨Finset.univ.val.map f, by simp⟩

private def foulkesContents {L S : Type} {a b : Nat}
    (e : Fin b × Fin a ≃ L) (f : L → S) : Sym (Sym S a) b :=
  foulkesSymOfFn fun i => foulkesSymOfFn fun j => f (e (i, j))

private theorem foulkesContents_surjective {L S : Type} {a b : Nat}
    (e : Fin b × Fin a ≃ L) : Function.Surjective (foulkesContents (S := S) e) := by
  intro s
  obtain ⟨outer, houter⟩ := foulkesEnumerateMultiset (X := Fin b) s.toMultiset
    (s.property.trans (Fintype.card_fin b).symm)
  have hinner (i : Fin b) : ∃ f : Fin a → S, Finset.univ.val.map f = (outer i).toMultiset :=
    foulkesEnumerateMultiset _ ((outer i).property.trans (Fintype.card_fin a).symm)
  choose inner hinner using hinner
  refine ⟨fun x => inner (e.symm x).1 (e.symm x).2, Subtype.ext ?_⟩
  change Finset.univ.val.map (fun i => (foulkesSymOfFn
    (fun j => inner (e.symm (e (i, j))).1 (e.symm (e (i, j))).2))) = s.toMultiset
  simp only [e.symm_apply_apply]
  have h : ∀ i, foulkesSymOfFn (inner i) = outer i := fun i => Subtype.ext (hinner i)
  simpa only [h] using houter

private def foulkesWreathRange {L : Type} {a b : Nat} (e : Fin b × Fin a ≃ L) :
    Subgroup (Equiv.Perm L) :=
  MonoidHom.range (MonoidHom.comp (Equiv.permCongrHom e).toMonoidHom
    (TauCeti.WreathProduct.imprimitiveToPerm (Equiv.Perm (Fin a)) (Fin b) (Fin a)))

private theorem foulkesWreathRange_iff {L : Type} {a b : Nat}
    (e : Fin b × Fin a ≃ L) (p : Equiv.Perm L) :
    p ∈ foulkesWreathRange e ↔ ∃ t : Equiv.Perm (Fin b),
      ∀ x, (e.symm (p (e x))).1 = t x.1 := by
  let w := TauCeti.WreathProduct.imprimitiveToPerm (Equiv.Perm (Fin a)) (Fin b) (Fin a)
  let c := e.permCongr
  have h : p ∈ foulkesWreathRange e ↔ c.symm p ∈ w.range := by
    constructor
    · rintro ⟨u, hu⟩
      change c (w u) = p at hu
      exact ⟨u, c.injective (hu.trans (c.apply_symm_apply p).symm)⟩
    · rintro ⟨u, hu⟩
      exact ⟨u, (congrArg c hu).trans (c.apply_symm_apply p)⟩
  rw [h, TauCeti.WreathProduct.mem_range_imprimitiveToPerm_iff]
  rfl

-- The two implications retain repeated colours and repeated block contents.
private theorem foulkesContents_eq_iff {L S : Type} {a b : Nat}
    (e : Fin b × Fin a ≃ L) (f g : L → S) :
    foulkesContents e f = foulkesContents e g ↔
      ∃ p : foulkesWreathRange e, ∀ x, g (p.val x) = f x := by
  constructor
  · intro h
    have houter : Finset.univ.val.map (fun i => foulkesSymOfFn (fun j => f (e (i, j)))) =
        Finset.univ.val.map (fun i => foulkesSymOfFn (fun j => g (e (i, j)))) :=
      congrArg Sym.toMultiset h
    obtain ⟨t, ht⟩ := foulkesMultisetPerm houter
    have hi (i : Fin b) : ∃ q : Equiv.Perm (Fin a), ∀ j, g (e (t i, q j)) = f (e (i, j)) :=
      foulkesMultisetPerm (show Finset.univ.val.map (fun j => f (e (i, j))) =
        Finset.univ.val.map (fun j => g (e (t i, j))) from congrArg Sym.toMultiset (ht i).symm)
    choose q hq using hi
    let u := (Equiv.prodCongrRight q).trans (t.prodCongr (Equiv.refl (Fin a)))
    let p := e.permCongr u
    have hp : p ∈ foulkesWreathRange e := (foulkesWreathRange_iff e p).2 ⟨t, by
      intro x
      change (e.symm (e (u (e.symm (e x))))).1 = t x.1
      rw [e.symm_apply_apply, e.symm_apply_apply]
      rfl⟩
    refine ⟨⟨p, hp⟩, fun x => ?_⟩
    change g (e (u (e.symm x))) = f x
    exact (hq (e.symm x).1 (e.symm x).2).trans (congrArg f (e.apply_symm_apply x))
  · rintro ⟨p, hp⟩
    obtain ⟨t, ht⟩ := (foulkesWreathRange_iff e p.val).1 p.property
    let u := e.permCongr.symm p.val
    have hf (x : Fin b × Fin a) : (u x).1 = t x.1 := ht x
    have hfinv (x : Fin b × Fin a) : (u.symm x).1 = t.symm x.1 := by
      apply t.injective
      rw [t.apply_symm_apply, ← hf, u.apply_symm_apply]
    let q (i : Fin b) : Equiv.Perm (Fin a) :=
      { toFun := fun j => (u (i, j)).2
        invFun := fun j => (u.symm (t i, j)).2
        left_inv := fun j => by
          have he : (t i, (u (i, j)).2) = u (i, j) := Prod.ext (hf (i, j)).symm rfl
          change (u.symm (t i, (u (i, j)).2)).2 = j
          rw [he, u.symm_apply_apply]
        right_inv := fun j => by
          have he : (i, (u.symm (t i, j)).2) = u.symm (t i, j) :=
            Prod.ext (by rw [hfinv, t.symm_apply_apply]) rfl
          change (u (i, (u.symm (t i, j)).2)).2 = j
          rw [he, u.apply_symm_apply] }
    have hblocks (i : Fin b) :
        foulkesSymOfFn (fun j => f (e (i, j))) = foulkesSymOfFn (fun j => g (e (t i, j))) := by
      apply Subtype.ext
      have heq : (fun j => f (e (i, j))) = (fun j => g (e (t i, j))) ∘ q i := by
        funext j
        have he : (t i, q i j) = u (i, j) := Prod.ext (hf (i, j)).symm rfl
        change f (e (i, j)) = g (e (t i, q i j))
        rw [he]
        change f (e (i, j)) = g (e (e.symm (p.val (e (i, j)))))
        rw [e.apply_symm_apply]
        exact (hp _).symm
      change Finset.univ.val.map (fun j => f (e (i, j))) =
        Finset.univ.val.map (fun j => g (e (t i, j)))
      rw [heq, ← Multiset.map_map, Multiset.map_univ_val_equiv]
    apply Subtype.ext
    have heq : (fun i => foulkesSymOfFn (fun j => f (e (i, j)))) =
      (fun i => foulkesSymOfFn (fun j => g (e (i, j)))) ∘ t := funext hblocks
    change Finset.univ.val.map (fun i => foulkesSymOfFn (fun j => f (e (i, j)))) =
      Finset.univ.val.map (fun i => foulkesSymOfFn (fun j => g (e (i, j))))
    rw [heq, ← Multiset.map_map, Multiset.map_univ_val_equiv]

-- Moving the coset to the identity coset leaves precisely the subgroup action.
private noncomputable def foulkesCosetOrbits {G X : Type} [Group G] [MulAction G X]
    (H : Subgroup G) :
    letI : MulAction H X := MulAction.compHom X H.subtype
    Quotient (MulAction.orbitRel G ((G ⧸ H) × X)) ≃ Quotient (MulAction.orbitRel H X) := by
  letI : MulAction H X := MulAction.compHom X H.subtype
  let base : G ⧸ H := QuotientGroup.mk 1
  let i (x : X) := (base, x)
  have hi (x y : X) : MulAction.orbitRel G ((G ⧸ H) × X) (i x) (i y) ↔
      MulAction.orbitRel H X x y := by
    change (∃ g : G, g • i y = i x) ↔ ∃ h : H, h • y = x
    constructor
    · rintro ⟨g, hg⟩
      have hbase : (QuotientGroup.mk g : G ⧸ H) = QuotientGroup.mk 1 := by
        have hh := congrArg Prod.fst hg
        change (QuotientGroup.mk (g * 1) : G ⧸ H) = QuotientGroup.mk 1 at hh
        simpa only [mul_one] using hh
      have hmem : g ∈ H := by simpa using QuotientGroup.eq.mp hbase.symm
      exact ⟨⟨g, hmem⟩, congrArg Prod.snd hg⟩
    · rintro ⟨h, hh⟩
      refine ⟨h.val, Prod.ext ?_ hh⟩
      change (QuotientGroup.mk (h.val * 1) : G ⧸ H) = QuotientGroup.mk 1
      rw [mul_one]
      exact (QuotientGroup.eq.mpr (by simpa only [inv_one, one_mul] using h.property)).symm
  let lift := Quotient.map i (fun x y h => (hi x y).2 h)
  refine (Equiv.ofBijective lift ⟨?_, ?_⟩).symm
  · intro x y
    refine Quotient.inductionOn₂ x y (fun x y h => ?_)
    exact Quotient.sound ((hi x y).1 (Quotient.exact h))
  · intro q
    induction q using Quotient.inductionOn with
    | _ p =>
      obtain ⟨c, x⟩ := p
      induction c using Quotient.inductionOn with
      | _ g =>
        refine ⟨Quotient.mk _ (g⁻¹ • x), ?_⟩
        symm
        apply Quotient.sound
        exact ⟨g, Prod.ext (congrArg QuotientGroup.mk (mul_one g)) (smul_inv_smul g x)⟩

private abbrev foulkesColourAction {L S : Type} (d : S →₀ Nat) [Fintype L] [DecidableEq S] :
    MulAction (Equiv.Perm L) {f : L → S // (Finset.univ.val.map f).toFinsupp = d} where
  smul p f := ⟨f.val ∘ p.symm, by
    rw [← Multiset.map_map, Multiset.map_univ_val_equiv]
    exact f.property⟩
  one_smul f := Subtype.ext rfl
  mul_smul p q f := Subtype.ext rfl

private noncomputable def foulkesFixedColours {L S : Type} [Fintype L] [Fintype S]
    [DecidableEq S] (d : S →₀ Nat) (p : Equiv.Perm L) :
    letI := foulkesColourAction (L := L) d
    MulAction.fixedBy {f : L → S // (Finset.univ.val.map f).toFinsupp = d} p ≃
      {f : L → S // f ∘ p = f ∧ ∀ i, (Finset.univ.filter fun x => f x = i).card = d i} := by
  letI := foulkesColourAction (L := L) d
  have hfixed (f : L → S) (hd : (Finset.univ.val.map f).toFinsupp = d) :
      p • (⟨f, hd⟩ : {f : L → S // (Finset.univ.val.map f).toFinsupp = d}) = ⟨f, hd⟩
        ↔ f ∘ p = f := by
    constructor
    · intro h
      funext x
      have hx := congrFun (congrArg Subtype.val h) (p x)
      change f (p.symm (p x)) = f (p x) at hx
      rw [p.symm_apply_apply] at hx
      exact hx.symm
    · intro h
      apply Subtype.ext
      funext x
      change f (p.symm x) = f x
      have hx := congrFun h (p.symm x)
      simpa only [Function.comp_apply, p.apply_symm_apply] using hx.symm
  have hcontent (f : L → S) : (Finset.univ.val.map f).toFinsupp = d ↔
      ∀ i, (Finset.univ.filter fun x => f x = i).card = d i := by
    rw [Finsupp.ext_iff]
    refine forall_congr' fun i => ?_
    rw [Multiset.toFinsupp_apply, Multiset.count_map, Finset.card_def, Finset.filter_val]
    simp only [eq_comm (a := i)]
  exact
    { toFun := fun f => ⟨f.val.val, (hfixed _ _).mp f.property, (hcontent _).mp f.val.property⟩
      invFun := fun f => ⟨⟨f.val, (hcontent _).mpr f.property.2⟩, (hfixed _ _).mpr f.property.1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

private def foulkesNestedContent {S : Type} [DecidableEq S] {a b : Nat}
    (s : Sym (Sym S a) b) : S →₀ Nat :=
  (s.toMultiset.bind Sym.toMultiset).toFinsupp

private theorem foulkesNestedContent_contents {L S : Type} [Fintype L] [DecidableEq S]
    {a b : Nat} (e : Fin b × Fin a ≃ L) (f : L → S) :
    foulkesNestedContent (foulkesContents e f) = (Finset.univ.val.map f).toFinsupp := by
  apply congrArg Multiset.toFinsupp
  change (Finset.univ.val.map (fun i => foulkesSymOfFn (fun j => f (e (i, j))))).bind
    Sym.toMultiset = Finset.univ.val.map f
  rw [Multiset.bind_map]
  change Finset.univ.val.bind (fun i => Finset.univ.val.map (fun j => f (e (i, j)))) =
    Finset.univ.val.map f
  rw [← Multiset.map_univ_val_equiv e, Multiset.map_map]
  rw [← Finset.univ_product_univ, Finset.product_val]
  change _ = (Finset.univ.val.bind
    (fun i : Fin b => Finset.univ.val.map (Prod.mk i))).map (f ∘ e)
  rw [Multiset.map_bind]
  congr 1
  funext i
  rw [Multiset.map_map]
  rfl

private noncomputable def foulkesColourOrbits {L S : Type} [Fintype L] [DecidableEq S]
    {a b : Nat} (e : Fin b × Fin a ≃ L) (d : S →₀ Nat) :
    letI := foulkesColourAction (L := L) d
    let H := foulkesWreathRange e
    let X := {f : L → S // (Finset.univ.val.map f).toFinsupp = d}
    letI : MulAction H X := MulAction.compHom X H.subtype
    Quotient (MulAction.orbitRel H X) ≃ {s : Sym (Sym S a) b // foulkesNestedContent s = d} := by
  intro H X
  letI := foulkesColourAction (L := L) d
  letI : MulAction H X := MulAction.compHom X H.subtype
  let m (x : X) : {s : Sym (Sym S a) b // foulkesNestedContent s = d} :=
    ⟨foulkesContents e x.val, (foulkesNestedContent_contents e x.val).trans x.property⟩
  have hm (x y : X) : m x = m y ↔ MulAction.orbitRel H X x y := by
    rw [Subtype.ext_iff]
    change foulkesContents e x.val = foulkesContents e y.val ↔ ∃ h : H, h • y = x
    rw [foulkesContents_eq_iff]
    constructor
    · rintro ⟨p, hp⟩
      exact ⟨p⁻¹, Subtype.ext (funext hp)⟩
    · rintro ⟨h, hh⟩
      exact ⟨h⁻¹, congrFun (congrArg Subtype.val hh)⟩
  let lift := Quotient.lift m (fun x y h => (hm x y).2 h)
  refine Equiv.ofBijective lift ⟨?_, ?_⟩
  · intro x y
    refine Quotient.inductionOn₂ x y (fun x y h => ?_)
    exact Quotient.sound ((hm x y).1 h)
  · intro s
    obtain ⟨f, hf⟩ := foulkesContents_surjective e s.val
    have hd := (foulkesNestedContent_contents e f).symm.trans
      ((congrArg foulkesNestedContent hf).trans s.property)
    exact ⟨Quotient.mk _ ⟨f, hd⟩, Subtype.ext hf⟩

private theorem foulkesCycleCoefficient {L S : Type} [Fintype L] [DecidableEq L]
    [Fintype S] [DecidableEq S] (H : Subgroup (Equiv.Perm L)) (d : S →₀ Nat)
    (p : Equiv.Perm L) :
    letI := foulkesColourAction (L := L) d
    let X := {f : L → S // (Finset.univ.val.map f).toFinsupp = d}
    (Nat.card {q : Equiv.Perm L ⧸ H // p • q = q} : ℂ) *
      (MvPolynomial.psumPart S ℂ p.partition).coeff d =
      (Nat.card (MulAction.fixedBy ((Equiv.Perm L ⧸ H) × X) p) : ℂ) := by
  intro X
  classical
  let _ := foulkesColourAction (L := L) d
  let equiv : MulAction.fixedBy ((Equiv.Perm L ⧸ H) × X) p ≃
      {q : Equiv.Perm L ⧸ H // p • q = q} × MulAction.fixedBy X p :=
    { toFun := fun x =>
        (⟨x.val.1, congrArg Prod.fst x.property⟩, ⟨x.val.2, congrArg Prod.snd x.property⟩)
      invFun := fun x => ⟨(x.1.val, x.2.val), Prod.ext x.1.property x.2.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr equiv, Nat.card_prod, Nat.cast_mul]
  congr 1
  rw [TauCeti.coeff_psumPart_partition, Nat.card_congr (foulkesFixedColours d p),
    Nat.card_eq_fintype_card, Fintype.card_subtype]
  apply congrArg (fun n : Nat => (n : ℂ))
  apply congrArg Finset.card
  ext f
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  refine and_congr_right fun _ => forall_congr' fun i => ?_
  apply (show ∀ (n m k : Nat), n = m → (n = k ↔ m = k) from fun _ _ _ h => h ▸ Iff.rfl)
  apply congrArg Finset.card
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

private theorem foulkesBurnside {G X Y : Type} [Group G] [Fintype G] [Finite X]
    [Fintype Y] [MulAction G X]
    (e : Quotient (MulAction.orbitRel G X) ≃ Y) :
    (∑ g : G, (Nat.card (MulAction.fixedBy X g) : ℂ)) =
      (Fintype.card Y : ℂ) * (Fintype.card G : ℂ) := by
  let _ (g : G) : Fintype (MulAction.fixedBy X g) := Fintype.ofFinite _
  let _ : Fintype (Quotient (MulAction.orbitRel G X)) := Fintype.ofEquiv Y e.symm
  rw [← Nat.cast_mul, ← Nat.cast_sum]
  congr 1
  simp only [Nat.card_eq_fintype_card, ← Fintype.card_congr e,
    MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group]

private theorem foulkesNestedEval {S : Type} [Fintype S] [DecidableEq S] (a b : Nat)
    (d : S →₀ Nat) :
    (MvPolynomial.eval₂ MvPolynomial.C
      (fun s : Sym S a => (s.toMultiset.map (MvPolynomial.X : S → MvPolynomial S ℂ)).prod)
      (MvPolynomial.hsymm (Sym S a) ℂ b)).coeff d =
      (Fintype.card {s : Sym (Sym S a) b // foulkesNestedContent s = d} : ℂ) := by
  classical
  let X : S → MvPolynomial S ℂ := MvPolynomial.X
  let ev : MvPolynomial (Sym S a) ℂ →+* MvPolynomial S ℂ :=
    MvPolynomial.eval₂Hom MvPolynomial.C (fun s => (s.toMultiset.map X).prod)
  have heval (s : Sym (Sym S a) b) :
      ev (s.toMultiset.map MvPolynomial.X).prod = MvPolynomial.monomial (foulkesNestedContent s) 1 := by
    rw [map_multiset_prod, Multiset.map_map]
    have h : ((ev : MvPolynomial (Sym S a) ℂ → MvPolynomial S ℂ) ∘ MvPolynomial.X) =
        fun t : Sym S a => (t.toMultiset.map X).prod := by
      funext t
      exact MvPolynomial.eval₂_X _ _ _
    rw [h, ← Multiset.prod_bind, ← Multiset.map_bind]
    exact TauCeti.prod_map_X_eq_monomial _
  change (ev (MvPolynomial.hsymm (Sym S a) ℂ b)).coeff d = _
  rw [MvPolynomial.hsymm, map_sum, MvPolynomial.coeff_sum]
  calc
    _ = ∑ s : Sym (Sym S a) b, (MvPolynomial.monomial (foulkesNestedContent s) (1 : ℂ)).coeff d := by
      apply Finset.sum_congr rfl
      intro s _
      exact congrArg (fun p : MvPolynomial S ℂ => p.coeff d) (heval s)
    _ = _ := by
      simp only [MvPolynomial.coeff_monomial, Finset.sum_boole, Fintype.card_subtype]

theorem FoulkesFrobeniusCharacteristic : (
∀ (a b : Nat), 4 ≤ a → 4 ≤ b →
  let N := a * b
  let G := Equiv.Perm (Fin N)
  let reindex : Fin b × Fin a ≃ Fin N :=
    Equiv.trans finProdFinEquiv (finCongr (Nat.mul_comm b a))
  let H : Subgroup G :=
    MonoidHom.range (MonoidHom.comp (Equiv.permCongrHom reindex).toMonoidHom
      (TauCeti.WreathProduct.imprimitiveToPerm (Equiv.Perm (Fin a)) (Fin b) (Fin a)))
  let F : FDRep Complex G :=
    TauCeti.indFDRep (S := H) (FDRep.of (Representation.trivial Complex ↥H Complex))
  let χ := TauCeti.ClassFunction.ofFDRep F
  ∀ (σ : Type) [Fintype σ],
    letI : DecidableEq σ := Classical.decEq σ
    Finset.sum Finset.univ (fun shape : Nat.Partition N =>
      TauCeti.ClassFunction.characterPairing
        (TauCeti.ClassFunction.ofFDRep (TauCeti.spechtModuleℂ shape)) χ •
        TauCeti.schurPoly σ Complex shape) =
      MvPolynomial.eval₂ MvPolynomial.C
        (fun s : Sym σ a =>
          Multiset.prod (Multiset.map (MvPolynomial.X : σ → MvPolynomial σ Complex)
            (Sym.toMultiset s)))
        (MvPolynomial.hsymm (Sym σ a) Complex b)
) :=
(by
  intro a b ha hb N G reindex H F χ σ inst
  let _ : DecidableEq σ := Classical.decEq σ
  classical
  -- Alphabeta Math's trivial-induction steps 1.1–3.1 descend to left
  -- cosets and check bijectivity and equivariance. On the coinvariant
  -- model, the generator at x maps to the basis vector at x⁻¹H.
  -- Step 4.1 packages the isomorphism. For §2's Frobenius identity,
  -- the underlying representation equivalence suffices to compare traces.
  have hχ (p : G) : (χ : G → ℂ) p =
      (Nat.card {q : G ⧸ H // p • q = q} : ℂ) := by
    -- The finite permutation group gives H finite index and a finite coset set.
    let inductionComparison := TauCeti.indFDRepForgetEquiv
      (FDRep.of (Representation.trivial ℂ ↥H ℂ))
    let cosetEquiv := TauCeti.indTrivialEquiv ℂ H
    let comparison := inductionComparison.trans cosetEquiv
    change F.character p = _
    rw [← FDRep.character_ρ]
    exact (congrFun (Representation.char_iso comparison) p).trans
      (TauCeti.char_ofMulAction ℂ (G ⧸ H) p)
  -- The all-alphabet Schur-sum theorem supplies the cycle average even for
  -- Fin 3, where the degree exceeds the alphabet size. Compare at arbitrary
  -- content d using TauCeti's fixed-colouring coefficient theorem.
  rw [show (∑ shape : Nat.Partition N,
      TauCeti.ClassFunction.characterPairing
        (TauCeti.ClassFunction.ofFDRep (TauCeti.spechtModuleℂ shape)) χ •
        TauCeti.schurPoly σ ℂ shape) =
      (N.factorial : ℂ)⁻¹ •
        ∑ p : G, (χ : G → ℂ) p • MvPolynomial.psumPart σ ℂ p.partition
      from TauCeti.sum_characterPairing_smul_schurPoly σ χ]
  ext d
  let X := {f : Fin N → σ // (Finset.univ.val.map f).toFinsupp = d}
  let _ := foulkesColourAction (L := Fin N) d
  let Y := {s : Sym (Sym σ a) b // foulkesNestedContent s = d}
  let e : Quotient (MulAction.orbitRel G ((G ⧸ H) × X)) ≃ Y :=
    (foulkesCosetOrbits (X := X) H).trans (foulkesColourOrbits reindex d)
  have hcard : Fintype.card G = N.factorial := by
    change Fintype.card (Equiv.Perm (Fin N)) = N.factorial
    simp [Fintype.card_perm]
  -- §2 passes from ordered parabolic blocks to the wreath product by
  -- forgetting column order. Here the wreath range criterion implements
  -- that step directly: match the outer multiset, then each inner multiset.
  -- Burnside counts diagonal orbits at fixed total content. This includes
  -- the outer block permutation action alongside the inner fibre actions.
  have havg : (∑ p : G, (χ : G → ℂ) p •
        (MvPolynomial.psumPart σ ℂ p.partition).coeff d) =
      (Fintype.card Y : ℂ) * (N.factorial : ℂ) := by
    calc
      _ = ∑ p : G, (Nat.card (MulAction.fixedBy ((G ⧸ H) × X) p) : ℂ) := by
        apply Finset.sum_congr rfl
        intro p _
        rw [hχ, smul_eq_mul]
        exact foulkesCycleCoefficient H d p
      _ = _ := by
        rw [← hcard]
        exact foulkesBurnside e
  -- The article's §5 defect concerns the 18 March 2020 NSF preprint of
  -- Dörfler–Ikenmeyer–Panova (https://par.nsf.gov/servlets/purl/10173796),
  -- Prop. 4.5 (PDF p. 10) and the propagated Prop. 4.8 (PDF p. 12).
  -- A repeated third-weight-one monomial contributes [a]_(q²) in place
  -- of the printed [a]_q. At a = b = 4 and shape (11,3,2), the six Weyl
  -- counts 14 - 10 - 9 + 5 + 4 - 3 give 1 against the printed value 3.
  -- This identity uses the nested evaluation, which counts every repeated
  -- entry with its full multiplicity before any low-third-weight formula.
  simp only [MvPolynomial.coeff_smul, MvPolynomial.coeff_sum]
  rw [havg, foulkesNestedEval]
  change (N.factorial : ℂ)⁻¹ * ((Fintype.card Y : ℂ) * (N.factorial : ℂ)) = _
  rw [mul_comm (Fintype.card Y : ℂ), ← mul_assoc,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)), one_mul])

#print axioms FoulkesFrobeniusCharacteristic

-- Check the proof, its statement, and every reachable declaration defined
-- in this file. Imported library declarations are leaves.
run_cmd do
  let env ← Lean.getEnv
  let theoremName := `FoulkesFrobeniusCharacteristic
  let mut pending := #[theoremName]
  let mut seen : Lean.NameSet := {}
  let mut localCount : Nat := 0
  for _ in [:10000] do
    if pending.isEmpty then break
    let name := pending.back!
    pending := pending.pop
    if seen.contains name then continue
    seen := seen.insert name
    if name == `TrivialInductionCosetPermutation then
      throwError "Undeclared dependency {name}"
    if let some idx := env.getModuleIdxFor? name then
      let modName := env.allImportedModuleNames[idx]!
      if (`FoulkesThreeRow).isPrefixOf modName then
        throwError "Unexpected project dependency {name} from {modName}"
    else
      let some info := env.find? name | throwError "Unresolved declaration {name}"
      localCount := localCount + 1
      for dep in info.getUsedConstantsAsSet do
        pending := pending.push dep
  unless pending.isEmpty do
    throwError "Dependency audit did not finish"
  for name in [`TauCeti.indFDRepForgetEquiv, `TauCeti.indTrivialEquiv,
      `Representation.char_iso, `FDRep.character_ρ, `TauCeti.char_ofMulAction,
      `TauCeti.sum_characterPairing_smul_schurPoly, `TauCeti.WreathProduct.mem_range_imprimitiveToPerm_iff,
      `TauCeti.coeff_psumPart_partition, `MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group,
      `TauCeti.prod_map_X_eq_monomial, `MvPolynomial.hsymm, `MvPolynomial.psumPart] do
    unless seen.contains name do
      throwError "Missing expected supplier {name}"
  Lean.logInfo m!"Audited {localCount} local declarations and {seen.size} total names. No project declaration used."

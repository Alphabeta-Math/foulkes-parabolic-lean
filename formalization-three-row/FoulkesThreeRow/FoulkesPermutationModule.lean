import TauCeti.RepresentationTheory.Symmetric.FrobeniusCharacteristic
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Bialternant
import TauCeti.RepresentationTheory.Induction.Permutation
import TauCeti.RepresentationTheory.Induction.FiniteDimensional.Adjunction
import TauCeti.GroupTheory.Perm.WreathProduct.Basic
import FoulkesThreeRow.ComplexSpechtModule
import FoulkesThreeRow.TrivialInductionCosetPermutation

set_option maxHeartbeats 2000000

private noncomputable def foulkesBlock {a b : Nat} {L : Type}
    (e : Fin b × Fin a ≃ L) (i : Fin b) : Finset L :=
  Finset.univ.map ⟨fun j => e (i, j), fun _ _ h => congrArg Prod.snd (e.injective h)⟩

private theorem memFoulkesBlock {a b : Nat} {L : Type} (e : Fin b × Fin a ≃ L)
    (i : Fin b) (x : L) : x ∈ foulkesBlock e i ↔ (e.symm x).1 = i := by
  constructor
  · intro hx
    obtain ⟨j, -, rfl⟩ := Finset.mem_map.mp hx
    exact congrArg Prod.fst (e.symm_apply_apply (i, j))
  · intro hx
    apply Finset.mem_map.mpr
    refine ⟨(e.symm x).2, Finset.mem_univ _, ?_⟩
    change e (i, (e.symm x).2) = x
    rw [← hx]
    exact e.apply_symm_apply x

private theorem relabelFoulkesBlock {a b : Nat} {L : Type}
    (e f : Fin b × Fin a ≃ L) (g : Equiv.Perm L) (t : Equiv.Perm (Fin b))
    (h : ∀ p, (f.symm (g (e p))).1 = t p.1) (i : Fin b) :
    Equiv.finsetCongr g (foulkesBlock e i) = foulkesBlock f (t i) := by
  ext x
  change x ∈ (foulkesBlock e i).map g.toEmbedding ↔ x ∈ foulkesBlock f (t i)
  rw [Finset.mem_map_equiv, memFoulkesBlock, memFoulkesBlock]
  have hx := h (e.symm (g.symm x))
  rw [e.apply_symm_apply, g.apply_symm_apply] at hx
  rw [hx, t.injective.eq_iff]

private theorem enumerateFoulkesBlocks {a b : Nat} {L : Type} (Q : Finset (Finset L))
    (hc : Q.card = b) (hs : ∀ B ∈ Q, Finset.card B = a)
    (hd : ∀ B ∈ Q, ∀ C ∈ Q, B ≠ C → Disjoint B C)
    (hu : ∀ x : L, ∃ B ∈ Q, x ∈ B) :
    ∃ f : Fin b × Fin a ≃ L, ∃ B : Fin b ≃ ↥Q, ∀ i, foulkesBlock f i = (B i).val := by
  let B := (Finset.equivFinOfCardEq hc).symm
  let point (i : Fin b) := (Finset.equivFinOfCardEq (hs _ (B i).property)).symm
  let label (p : Fin b × Fin a) : L := (point p.1 p.2).val
  have hinj : Function.Injective label := by
    rintro ⟨i, j⟩ ⟨k, l⟩ h
    change (point i j).val = (point k l).val at h
    have hi : i = k := by
      by_contra hne
      have hB : (B i).val ≠ (B k).val := fun he => hne (B.injective (Subtype.ext he))
      exact Finset.disjoint_left.mp (hd _ (B i).property _ (B k).property hB)
        (point i j).property (by rw [h]; exact (point k l).property)
    subst k
    exact Prod.ext rfl ((point i).injective (Subtype.ext h))
  have hsurj : Function.Surjective label := by
    intro x
    obtain ⟨C, hC, hx⟩ := hu x
    obtain ⟨i, hi⟩ := B.surjective ⟨C, hC⟩
    have hx' : x ∈ (B i).val := by rw [hi]; exact hx
    obtain ⟨j, hj⟩ := (point i).surjective ⟨x, hx'⟩
    exact ⟨(i, j), congrArg Subtype.val hj⟩
  let f := Equiv.ofBijective label ⟨hinj, hsurj⟩
  refine ⟨f, B, fun i => Finset.ext fun x => ?_⟩
  constructor
  · intro hx
    obtain ⟨j, -, rfl⟩ := Finset.mem_map.mp hx
    exact (point i j).property
  · intro hx
    obtain ⟨j, hj⟩ := (point i).surjective ⟨x, hx⟩
    exact Finset.mem_map.mpr ⟨j, Finset.mem_univ _, congrArg Subtype.val hj⟩

private theorem foulkesBlockInjective {a b : Nat} {L : Type}
    (e : Fin b × Fin a ≃ L) (j : Fin a) : Function.Injective (foulkesBlock e) := by
  intro i k h
  have hi : e (i, j) ∈ foulkesBlock e i :=
    (memFoulkesBlock e i _).mpr (congrArg Prod.fst (e.symm_apply_apply (i, j)))
  rw [h] at hi
  simpa only [memFoulkesBlock, e.symm_apply_apply] using hi

private theorem relabelFoulkesBlockFamily {b : Nat} {L : Type} [DecidableEq L]
    (B C : Fin b → Finset L) (g : Equiv.Perm L) (t : Equiv.Perm (Fin b))
    (h : ∀ i, Equiv.finsetCongr g (B i) = C (t i)) :
    (Finset.univ.image B).map (Equiv.finsetCongr g).toEmbedding = Finset.univ.image C := by
  ext D
  simp only [Finset.mem_map, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, hD⟩
    exact ⟨t i, (h i).symm.trans hD⟩
  · rintro ⟨k, rfl⟩
    obtain ⟨i, rfl⟩ := t.surjective k
    exact ⟨B i, ⟨i, rfl⟩, h i⟩

private theorem relabelFoulkesBlockFamily_eq_self_iff {a b : Nat} {L : Type}
    [DecidableEq L] (e : Fin b × Fin a ≃ L) (j : Fin a) (g : Equiv.Perm L) :
    (Finset.univ.image (foulkesBlock e)).map (Equiv.finsetCongr g).toEmbedding =
      Finset.univ.image (foulkesBlock e) ↔
    ∃ t : Equiv.Perm (Fin b), ∀ p, (e.symm (g (e p))).1 = t p.1 := by
  constructor
  · intro h
    have hindex (i : Fin b) :
        ∃ k, Equiv.finsetCongr g (foulkesBlock e i) = foulkesBlock e k := by
      have hi : foulkesBlock e i ∈ Finset.univ.image (foulkesBlock e) :=
        Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
      have himage := Finset.mem_map_of_mem (Equiv.finsetCongr g).toEmbedding hi
      rw [h] at himage
      obtain ⟨k, -, hk⟩ := Finset.mem_image.mp himage
      exact ⟨k, hk.symm⟩
    choose index hindex using hindex
    have hinj : Function.Injective index := by
      intro i k hik
      apply foulkesBlockInjective e j
      apply (Equiv.finsetCongr g).injective
      rw [hindex i, hindex k, hik]
    let t := Equiv.ofBijective index ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩
    refine ⟨t, fun p => (memFoulkesBlock e (index p.1) _).mp ?_⟩
    rw [← hindex]
    exact Finset.mem_map_of_mem g.toEmbedding
      ((memFoulkesBlock e p.1 _).mpr (congrArg Prod.fst (e.symm_apply_apply p)))
  · rintro ⟨t, ht⟩
    exact relabelFoulkesBlockFamily _ _ g t (relabelFoulkesBlock e e g t ht)

private theorem foulkesCosetEquiv {G X : Type} [Group G] [MulAction G X]
    (x : X) (H : Subgroup G) (hH : H = MulAction.stabilizer G x)
    (htrans : ∀ y : X, ∃ g : G, g • x = y) :
    ∃ e : (G ⧸ H) ≃ X, ∀ (g : G) (q : G ⧸ H), e (g • q) = g • e q := by
  subst H
  let incl : MulAction.orbit G x ≃ X :=
    Equiv.ofBijective Subtype.val ⟨Subtype.val_injective, fun y => ⟨⟨y, htrans y⟩, rfl⟩⟩
  let e := (MulAction.orbitEquivQuotientStabilizer G x).symm.trans incl
  refine ⟨e, fun g q => ?_⟩
  exact MulAction.ofQuotientStabilizer_smul G x g q

theorem FoulkesPermutationModule : (
∀ (a b : Nat), 4 ≤ a → 4 ≤ b →
  let N := a * b
  let L := Fin N
  let G := Equiv.Perm L
  let reindex : Fin b × Fin a ≃ L :=
    Equiv.trans finProdFinEquiv (finCongr (Nat.mul_comm b a))
  let H : Subgroup G :=
    MonoidHom.range (MonoidHom.comp (Equiv.permCongrHom reindex).toMonoidHom
      (TauCeti.WreathProduct.imprimitiveToPerm (Equiv.Perm (Fin a)) (Fin b) (Fin a)))
  let F : FDRep Complex G :=
    TauCeti.indFDRep (S := H) (FDRep.of (Representation.trivial Complex ↥H Complex))
  let IsBlockPartition : Finset (Finset L) → Prop := fun P =>
    P.card = b ∧
      (∀ B ∈ P, Finset.card B = a) ∧
      (∀ B ∈ P, ∀ C ∈ P, B ≠ C → Disjoint B C) ∧
      (∀ x : L, ∃ B ∈ P, x ∈ B)
  let X := Subtype IsBlockPartition
  let relabel : G → Finset (Finset L) → Finset (Finset L) := fun σ P =>
    Finset.map (Equiv.finsetCongr σ).toEmbedding P
  let relabel_closed (σ : G) (P : X) : IsBlockPartition (relabel σ P.val) := by
    obtain ⟨hcount, hsize, hdisjoint, hcover⟩ := P.property
    refine ⟨(Finset.card_map _).trans hcount, ?_, ?_, ?_⟩
    · intro B hB
      obtain ⟨B₀, hB₀, rfl⟩ := Finset.mem_map.mp hB
      exact (Finset.card_map _).trans (hsize B₀ hB₀)
    · intro B hB C hC hne
      obtain ⟨B₀, hB₀, rfl⟩ := Finset.mem_map.mp hB
      obtain ⟨C₀, hC₀, rfl⟩ := Finset.mem_map.mp hC
      exact (Finset.disjoint_map σ.toEmbedding).2
        (hdisjoint B₀ hB₀ C₀ hC₀ (fun h => hne (congrArg (Equiv.finsetCongr σ) h)))
    · intro x
      obtain ⟨B, hB, hx⟩ := hcover (σ.symm x)
      exact ⟨Equiv.finsetCongr σ B, Finset.mem_map_of_mem _ hB, Finset.mem_map_equiv.mpr hx⟩
  letI : MulAction G X :=
    { smul := fun σ P => ⟨relabel σ P.val, relabel_closed σ P⟩
      one_smul := fun P => by
        apply Subtype.ext
        change relabel (Equiv.refl L) P.val = P.val
        simp [relabel]
      mul_smul := fun σ τ P => by
        apply Subtype.ext
        change relabel (Equiv.trans τ σ) P.val = relabel σ (relabel τ P.val)
        simp only [relabel, Finset.map_map]
        exact congrArg (fun e : Finset L ≃ Finset L => Finset.map e.toEmbedding P.val)
          (Equiv.finsetCongr_trans τ σ).symm }
  letI : Finite X := Finite.of_injective Subtype.val Subtype.val_injective
  let P : FDRep Complex G := FDRep.of (Representation.ofMulAction Complex G X)
  let m : Nat.Partition N → Nat := fun shape =>
    Module.finrank Complex (Quiver.Hom (TauCeti.spechtModuleℂ shape) F)
  Nonempty (CategoryTheory.Iso P F) ∧
    ∀ shape : Nat.Partition N, m shape = Module.finrank Complex (Quiver.Hom (TauCeti.spechtModuleℂ shape) P)
) :=
(by
  intro a b ha hb N L G reindex H F isBlock X relabel closed P m
  classical
  -- Make the action from the reviewed statement available to typeclass search.
  let _ : MulAction G X :=
    { smul := fun g Q => ⟨relabel g Q.val, closed g Q⟩
      one_smul := fun Q => by
        apply Subtype.ext
        change relabel (Equiv.refl L) Q.val = Q.val
        simp [relabel]
      mul_smul := fun g h Q => by
        apply Subtype.ext
        change relabel (Equiv.trans h g) Q.val = relabel g (relabel h Q.val)
        simp only [relabel, Finset.map_map]
        exact congrArg (fun e : Finset L ≃ Finset L => Finset.map e.toEmbedding Q.val)
          (Equiv.finsetCongr_trans h g).symm }
  let _ : Finite X := Finite.of_injective Subtype.val Subtype.val_injective
  -- The article's §1 identifies the inducing subgroup via the action on the
  -- standard partition. Positivity of a gives a point in every standard fibre,
  -- so distinct indices give distinct blocks.
  let j : Fin a := ⟨0, by omega⟩
  let blocks := Finset.univ.image (foulkesBlock reindex)
  have memBlocks (i : Fin b) : foulkesBlock reindex i ∈ blocks :=
    Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  have hbase : isBlock blocks := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [show blocks = Finset.univ.image (foulkesBlock reindex) from rfl,
        Finset.card_image_of_injective _ (foulkesBlockInjective reindex j)]
      exact Fintype.card_fin b
    · intro B hB
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hB
      rw [foulkesBlock, Finset.card_map]
      exact Fintype.card_fin a
    · intro B hB C hC hne
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hB
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hC
      refine Finset.disjoint_left.mpr (fun x hx hy => hne ?_)
      have hi := (memFoulkesBlock reindex i x).mp hx
      have hk := (memFoulkesBlock reindex k x).mp hy
      exact congrArg (foulkesBlock reindex) (hi.symm.trans hk)
    · intro x
      let i := (reindex.symm x).1
      exact ⟨foulkesBlock reindex i, memBlocks i, (memFoulkesBlock reindex i x).mpr rfl⟩
  let base : X := ⟨blocks, hbase⟩
  -- Enumerate the target blocks and their points, using disjointness for
  -- injectivity and coverage for surjectivity. The resulting bijection
  -- sends the i-th standard block to the i-th target block.
  have htrans (Q : X) : ∃ g : G, g • base = Q := by
    obtain ⟨hc, hs, hd, hu⟩ := Q.property
    obtain ⟨f, B, hf⟩ := enumerateFoulkesBlocks Q.val hc hs hd hu
    let g : G := reindex.symm.trans f
    refine ⟨g, Subtype.ext ?_⟩
    change (Finset.univ.image (foulkesBlock reindex)).map (Equiv.finsetCongr g).toEmbedding = Q.val
    have ht : ∀ p, (f.symm (g (reindex p))).1 = (Equiv.refl (Fin b)) p.1 := by
      intro p
      change (f.symm (f (reindex.symm (reindex p)))).1 = p.1
      rw [reindex.symm_apply_apply, f.symm_apply_apply]
    have himage := relabelFoulkesBlockFamily (foulkesBlock reindex) (foulkesBlock f) g
      (Equiv.refl (Fin b)) (relabelFoulkesBlock reindex f g _ ht)
    rw [himage]
    ext C
    constructor
    · intro hC
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hC
      rw [hf]
      exact (B i).property
    · intro hC
      obtain ⟨i, hi⟩ := B.surjective ⟨C, hC⟩
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, (hf i).trans (congrArg Subtype.val hi)⟩
  -- The wreath range criterion uses permutations of the first coordinate.
  -- A permutation fixing the standard partition permutes its distinct
  -- fibres, and the same criterion transports back along reindex.
  let wreath := TauCeti.WreathProduct.imprimitiveToPerm (Equiv.Perm (Fin a)) (Fin b) (Fin a)
  let conjugate := reindex.permCongr
  have rangeIff (g : G) : g ∈ H ↔ conjugate.symm g ∈ wreath.range := by
    constructor
    · rintro ⟨w, hw⟩
      change conjugate (wreath w) = g at hw
      exact ⟨w, conjugate.injective (hw.trans (conjugate.apply_symm_apply g).symm)⟩
    · rintro ⟨w, hw⟩
      exact ⟨w, (congrArg conjugate hw).trans (conjugate.apply_symm_apply g)⟩
  have hH : H = MulAction.stabilizer G base := by
    ext g
    rw [rangeIff, TauCeti.WreathProduct.mem_range_imprimitiveToPerm_iff]
    change (∃ t : Equiv.Perm (Fin b), ∀ p, (reindex.symm (g (reindex p))).1 = t p.1) ↔
      g • base = base
    have hfix := relabelFoulkesBlockFamily_eq_self_iff reindex j g
    exact ⟨fun h => Subtype.ext (hfix.mpr h), fun h => hfix.mp (congrArg Subtype.val h)⟩
  -- Alphabeta Math's trivial induction steps 1.1–4.1 identify induction with
  -- the left-coset representation. The compiled supplier uses the finite
  -- coinvariant model and a shrunken carrier. For this finite coset type we
  -- can remove the shrink, and transport along the orbit map gH ↦ g • base.
  obtain ⟨e, he⟩ := foulkesCosetEquiv base H hH htrans
  obtain ⟨indIso⟩ := TrivialInductionCosetPermutation G H
  let cosetRep := Representation.ofMulAction Complex G (G ⧸ H)
  let cosetToPartition := (FDRep.ofShrinkEquiv cosetRep).trans
    (TauCeti.ofMulActionEquivCongr Complex e he)
  have permIso : CategoryTheory.Iso (FDRep.ofShrink cosetRep) P :=
    cosetToPartition.toLinearEquiv.toFDRepIso
      (fun g x => congr($(cosetToPartition.isIntertwining' g) x))
  let iso : CategoryTheory.Iso P F := (indIso.trans permIso).symm
  refine ⟨⟨iso⟩, fun shape => ?_⟩
  -- The registered ComplexSpechtModule constructs the complex polytabloid
  -- span. Here both reviewed Hom spaces use TauCeti's complexification of
  -- the rational Specht module. Postcomposition fixes that common source
  -- and gives a linear equivalence that preserves complex finrank.
  -- The article's §5 records a defect in the 18 March 2020 NSF copy of
  -- Dörfler–Ikenmeyer–Panova, Prop. 4.5 (PDF p. 10), propagated to Prop. 4.8
  -- (PDF p. 12). Repetition contributes [a]_(q²), while the printed formula
  -- uses [a]_q. At a = b = 4, the six Weyl counts for (11, 3, 2) give
  -- 14 - 10 - 9 + 5 + 4 - 3 = 1, while the printed formula gives 3.
  -- This endpoint uses the coset action and linear equivalence directly.
  -- The article applies the corrected weight count in §2.
  exact (CategoryTheory.Linear.homCongr Complex
    (CategoryTheory.Iso.refl (TauCeti.spechtModuleℂ shape)) iso.symm).finrank_eq)

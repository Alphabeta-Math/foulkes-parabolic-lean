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

# Project

## StandardSpechtPolytabloidBasis: The standard polytabloid basis of a Specht module

Main result; pending.

### Article

The set of standard $\nu$-polytabloids, $B_{\nu}$ = $\{ e_t \mid t\in\operatorname{SYT}(\nu)\}$ forms a basis of the Specht module $S^{\nu}$.

[Pál Hegedüs and Sai Praveen Madireddi, Some Properties of Generalized Foulkes Module, arXiv:2110.01055v2, §2, p. 3, unnumbered statement immediately before Lemma 5.

Supplies the source basis for Lemmas 5 and 6. Section 2, p. 2, defines SYT(ν) as the set of standard ν-tableaux and recalls tableaux, tabloids and polytabloids. The introduction identifies complex symmetric-group simples by partitions and specifies the trivial and sign cases.

blake-holman/SymmetricGroupRep, 741182c40fc3a561ef44da4a7994dd49c665e5f0, declares Lean and mathlib v4.32.2. Its sources explicitly give polytabloid, spechtModule : YoungDiagramOfSize n → SymmetricGroupRepresentation n, spechtModule_irreducible, existsUnique_iso_spechtModule, existsUnique_iso_spechtOuterTensor, linearIndependent_spechtStandardFamily, spechtModule_finrank_eq_card_standardYoungTableau, spechtModule_kronecker, spechtModule_singleRow, spechtModule_tensor_sign and spechtModule_transpose_iso_spechtSignTwist over ℂ. The independence and dimension statements can be combined to obtain the standard polytabloid basis. The package also includes FDRep.indResHomEquiv and finrank_hom_eq_kostkaNumber. The declaration spechtModule_pieri_vertical in Pieri.lean has the sign of S_2 and VerticalTwoStrip μ. For an arbitrary b, the representation-level Littlewood–Richardson theorem and the identification with vertical b-strips for the column partition are the route to check. A supplied AxiomAudit.lean contains guarded checks. Source inspection did not rerun these checks, the library is outside the pinned cache, and no license file was found in the pinned tree. Treat it as a candidate with unresolved direct reuse. https://github.com/blake-holman/SymmetricGroupRep/tree/741182c40fc3a561ef44da4a7994dd49c665e5f0/SymmetricGroupRep The general representation-level declaration is spechtModule_littlewoodRichardson {a b : ℕ} (μ : YoungDiagramOfSize a) (ν : YoungDiagramOfSize b) in LittlewoodRichardson.lean. It identifies induction of the outer product of these modules with the direct sum of the output Specht modules indexed by the Littlewood–Richardson tableau counts.](https://arxiv.org/pdf/2110.01055v2#page=3)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

```lean
-- pending
```

Immediate internal dependencies: none.

Existing repository dependencies: none.

Immediate external dependencies: MathlibRepOfMulAction (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [proof](FoulkesParabolic/StandardSpechtPolytabloidBasis.lean), [compilation evidence](evidence/StandardSpechtPolytabloidBasis-compile.json).

## YoungSubgroupSimpleOuterProducts: Simple modules of the product of two symmetric groups

Main result; pending.

### Article

The simple modules of $S_k\times S_{n-k}$ are the ones $S^\mu\times S^\lambda$ coming from pairs of Specht modules.

[Pál Hegedüs and Sai Praveen Madireddi, Some Properties of Generalized Foulkes Module, arXiv:2110.01055v2, §1, p. 2, preamble to Theorem 1.

Used to make the character calculation in Theorem 1 exhaustive. The source has μ⊢k and λ⊢n−k here, and × denotes the exterior tensor product with the two factors acting separately. Candidate declarations in the pinned SymmetricGroupRep source are spechtOuterTensor_irreducible and existsUnique_iso_spechtOuterTensor in ProductClassification.lean. The proof needs the Specht model, exterior tensor product and classification in the pinned environment.

Physlib (leanprover-community/physlib, Apache-2.0), ef0190f1b59a6504b8e4f7815a24fecbcce7f90c, declares Lean v4.36.0. Read its Lean tree and the source of Representation.prodMap and SlotAction.transform, plus invariance and Reynolds interfaces. The two cited declarations respectively give product actions and complex tensor-coordinate maps indexed by slots. No Specht or wreath-action implementation was found in the scoped read. The source is outside the v4.36.0-rc2 package cache. The similarly named meta-r0ze/physicslib f0891a41163ef1ec0b6051adc77869ed6329d8e9 was checked by tree and the two apparent Character/Frobenius hits, which has no identified supplier for the needed finite symmetric-group prerequisites. https://github.com/leanprover-community/physlib/tree/ef0190f1b59a6504b8e4f7815a24fecbcce7f90c/PhyslibAlpha/Mathematics

mathlib-initiative/EtingofRepresentationTheory, Apache-2.0, 752fe269b3233f08f0795aa4bcdc5b4c84be7a50 uses Lean v4.32.2. Reviewed relevant files under SymmetricGroup, Induction, InductionCoinduction and TensorPower. PartitionCharacterPolynomial.lean has partitionFDRep (n : ℕ) (la : Nat.Partition n) : FDRep ℂ (Equiv.Perm (Fin n)) in the namespace RepresentationTheory.SymmetricGroup.PartitionCharacterPolynomial.SymmetricGroup.PartitionCharacter, with partitionFDRep_simple and character formulas for its partition submodule model. A comparison to the source's labeled polytabloids and the desired basis would be additional. Transitivity.lean has exists_induction_transitivity_intertwiner under subgroup inclusions, and InductionCoinduction/FiniteIndexEquivalences.lean supplies indVEquivCoindV for subgroup finite index. TensorPowerRepresentations.lean has tensorPowerRepresentation for the diagonal action of a monoid on a tensor power over a commutative ring. LinearAlgebra/TensorPower/PermutationTrace.lean extends the trace calculation to factorwise endomorphisms composed with a slot permutation, with a finite-dimensional module over a field. The latter supplies a trace identity, so a separate proof must assemble those maps into a wreath representation. These declarations are source-inspected candidates outside the pinned cache. https://github.com/mathlib-initiative/EtingofRepresentationTheory/tree/752fe269b3233f08f0795aa4bcdc5b4c84be7a50/RepresentationTheory

The tristan-f-r/specht hit at 5f89e8678d7e5a272ee106b1e7b3d166e7409329 is Specht's matrix unitary-similarity criterion and its reverse direction has a sorry. The bounded Foulkes code search in the owner report found a conditional surjectivity/uniqueness result in lean-quality-indicators. Neither is a supplier for symmetric-group Specht multiplicities. The owner binary wreath mixed-Hom repository gives orbit and balanced-tensor tools in a binary tower. Its inspected declarations do not furnish the arbitrary S_b action on b tensor factors. No repository outside the cached owner project and mathlib was built or imported.](https://arxiv.org/pdf/2110.01055v2#page=2)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

```lean
-- pending
```

Immediate internal dependencies: none.

Existing repository dependencies: none.

Immediate external dependencies: MathlibRepRes, MathlibTensorRepresentation, MathlibMaschkeSemisimplicity, MathlibSpechtSchurDimensions (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [proof](FoulkesParabolic/YoungSubgroupSimpleOuterProducts.lean), [compilation evidence](evidence/YoungSubgroupSimpleOuterProducts-compile.json).

## InflatedSpechtPolytabloidBasis: The basis of the inflated Specht module

Main result; pending.

### Article

Lemma 5. The inflation $\operatorname{Inf}_{S_b}^{S_a \wr S_b} S^{\nu}$ has basis $B_{\nu,X} = \{ e_{t_X} \mid t\in\operatorname{SYT}(\nu)\}$ in the vector space $V$ of $\nu$-“polytabloids.”

[Pál Hegedüs and Sai Praveen Madireddi, Some Properties of Generalized Foulkes Module, arXiv:2110.01055v2, §2, p. 3, Lemma 5.

Here X∈H is fixed and selects the embedded wreath product that permutes its blocks. Definition 4, p. 3, supplies the replacement t_X and its polytabloid, with V based on the substituted tabloids. The quoted Lemma 5 calls V the vector space of ν-“polytabloids.” Construct the relabeling into the subspace of the tabloid space and verify equivariance via the block quotient to S_b. The convention on p. 2 is σX=(X_{σ(1)},…,X_{σ(b)}). With function composition of permutations in Lean this is right reindexing. Check the action direction at the quotient and relabeling. The permutation wreath construction uses the action of S_b on Fin b and the associated semidirect product. Mathlib's RegularWreathProduct uses the underlying group as the index type.](https://arxiv.org/pdf/2110.01055v2#page=3)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

```lean
-- pending
```

Immediate internal dependencies: StandardSpechtPolytabloidBasis.

Existing repository dependencies: none.

Immediate external dependencies: MathlibRepRes, MathlibSemidirectProjection (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [proof](FoulkesParabolic/InflatedSpechtPolytabloidBasis.lean), [compilation evidence](evidence/InflatedSpechtPolytabloidBasis-compile.json).

## GeneralizedFoulkesPolytabloidModel: The induced polytabloid model and its orbit-supported basis

Main result; pending.

### Article

Lemma 6. Fix a partition $\nu\vdash b$ and a $\nu$-tableau $t$. Let $V_0=\langle e_{t_X}\mid X\in H\rangle\leq V$. Then $V_0$ is $S_n$-invariant and as an $S_n$-module it is isomorphic to the generalized Foulkes module $F_{\nu}^ a = \operatorname{Inf}_{S_b}^{S_a \wr S_b} S^{\nu} \uparrow^{S_{n}}$. Further, $B_{\nu}^a = \{e_{s_Z} \mid Z \in I, s \in\operatorname{SYT}(\nu)\}$ is a basis of $V_0\cong F_{\nu}^a$ such that if $t$ is a $\nu$-tableau, $X\in H$ and

$$e_{t_X} = \sum_{e_{s_Z}\in B_\nu^a} c_{s,Z} e_{s_{Z}}$$

then $c_{s,Z}=0$ unless $X$ is in the $S_b$-orbit of $Z$.

[Pál Hegedüs and Sai Praveen Madireddi, Some Properties of Generalized Foulkes Module, arXiv:2110.01055v2, §2, pp. 3–4, Lemma 6.

This is the source model and fiber support used in equations (1)/(5), Lemma 9 and Lemma 10. The p. 2 convention is a,b≥2, n=ab, H=H_b^a the ordered partitions into b blocks of size a, and I=I_b^a a set of representatives for reindexing by S_b. The introduction, p. 1, fixes complex coefficients and gives the following module definitions. The Foulkes module $F_{b}^{a}$ is the permutation module of $S_{n}$ acting on the set of partitions of type $(a^b)$, that is on partitions of $\{1, 2, \ldots, n\}$ into $b$ sets of size $a$ each. The $\nu$-generalized Foulkes module is the induced module of this inflation to $S_{n}$, in formula, $F_\nu^a = \operatorname{Inf}_{S_b}^{S_a \wr S_b} S^{\nu} \uparrow^{S_{n}}$. When $\nu = (b)$, we recover the original Foulkes module, $F_{(b)}^a=F_b^a$. If, however, $a=1$ then $S_a\wr S_b=S_{b}$ and $F_\nu^1=S^\nu$.

Use Rep.res along the wreath quotient to implement inflation and Rep.ind along the block-stabilizer inclusion. Identify induction of the trivial module with the complex permutation module on the unordered partitions. Induction for a fixed orbit of labeled polytabloids gives the generalized model. Mathlib gives the induction adjunction and the coinvariant comparison. To transport the owner orbit sums to trivial-right-module induction, verify the balanced quotient, actions and normalization on generators.

The owner declarations were imported from the existing Lean 4.36.0-rc2 cache with mathlib 65d730f7150f21fdfa32f3e73a3f549c1f96a0e9. Their source files match the public pinned revision byte for byte. The four requested declarations use only propext, Classical.choice and Quot.sound. The owner supplied the local library. A public license was not identified in the reviewed README or top-level LICENSE URL. The checked types follow the supplier descriptions.

Proofs.InductionBimoduleOrbitSumBasis imports InductionBimoduleOrbitSumBasis. The maps concern the complex group algebras as left regular modules with twisted right actions of the same H under two conjugated embeddings. The finite-orbit-indexed basis evaluates by right multiplication by the sum. A supported dot corresponds to a singleton orbit, and finite H gives diagram realizations. To use an orbit sum after induction of the trivial right input, pass to the balanced tensor or coinvariant quotient and verify the resulting action and normalization. Inferring a basis of permutation-module or Specht Hom spaces from the bimodule type alone would be invalid. https://github.com/Alphabeta-Math/mackey-bimodule-diagrams-lean/blob/e365e037251b6961dd46aad7dd37066d28745dcf/Proofs/InductionBimoduleOrbitSumBasis.lean#L318-L352

@InductionBimoduleOrbitSumBasis : ∀ {U : Type u_1} [inst : Group U] (H G : Subgroup U) (α β : U)
  (hα : ∀ (h : ↥H), α * ↑h * α⁻¹ ∈ G) (hβ : ∀ (h : ↥H), β * ↑h * β⁻¹ ∈ G),
  let A := MonoidAlgebra ℂ ↥H;
  let B := MonoidAlgebra ℂ ↥G;
  have a := MackeyDiagrams.ConjEmbedding.ofConjugator α hα;
  have b := MackeyDiagrams.ConjEmbedding.ofConjugator β hβ;
  have φ := MonoidAlgebra.mapDomainAlgHom ℂ ℂ a.toHom;
  have ψ := MonoidAlgebra.mapDomainAlgHom ℂ ℂ b.toHom;
  have orbit := fun g => Set.range fun h => a.toHom h * g * (b.toHom h)⁻¹;
  let OrbitIndex := { s // ∃ g, ↑s = orbit g };
  have orbitSum := fun i => ∑ g ∈ ↑i, MonoidAlgebra.single g 1;
  have HomSpace :=
    { carrier := {f | (∀ (s x : B), f (s * x) = s * f x) ∧ ∀ (r : A) (x : B), f (x * φ r) = f x * ψ r}, add_mem' := ⋯,
      zero_mem' := ⋯, smul_mem' := ⋯ };
  ∃ basis,
    (∀ (i : OrbitIndex) (x : B), ↑(basis i) x = x * orbitSum i) ∧
      (∀ (g : ↥G), (∃ d, d.element = g) ↔ orbit g = {g}) ∧
        (Finite ↥H → ∀ (i : OrbitIndex), ∃ d, ∀ (x : B), d.eval.toLinearMap x.coeff = (↑(basis i) x).coeff)](https://arxiv.org/pdf/2110.01055v2#page=3)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

```lean
-- pending
```

Immediate internal dependencies: InflatedSpechtPolytabloidBasis.

Existing repository dependencies: none.

Immediate external dependencies: MathlibRepInd, MathlibRepIndResHomEquiv, MathlibOrbitStabilizer, MathlibRepOfMulAction (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [proof](FoulkesParabolic/GeneralizedFoulkesPolytabloidModel.lean), [compilation evidence](evidence/GeneralizedFoulkesPolytabloidModel-compile.json).

## IntersectionProfileRestrictionDecomposition: Restriction by block-intersection partition type

Main result; pending.

### Article

Note that $X\in P_\lambda$, $\sigma\in S_b$ implies $\sigma X\in P_\lambda$, so $I\cap P_\lambda$ is a set of representatives of $S_b$-orbits of $H$ that lie in $P_\lambda$. The set $\{ e_{t_{X}} \mid X \in I\cap P_{\lambda},\, t\in\operatorname{SYT}(\nu)\}$ is a basis of $V_{\nu, a}^{\lambda}$. Indeed, the vector space they generate is $S_k\times S_{n-k}$-invariant and

$$\bigcup_{\lambda\in\Omega_k} \{ e_{t_{X}} \mid X \in I\cap P_{\lambda},\, t\in\operatorname{SYT}(\nu)\}=B_\nu^a.$$

The mentioned decomposition is thus

$$F_{\nu}^a \downarrow_{S_k \times S_{n-k} } = \bigoplus_{\lambda \in \Omega_k} V_{\nu, a}^{\lambda}.\tag{5}$$

For an integer $0<k<n$ we define $\Omega_k$ as the set of partitions of $k$ which are subpartitions of $(a^b)$, that is all parts are of size less than or equal to $a$. Then the restriction of the generalized Foulkes module to $S_k\times S_{n-k}$ has a natural decomposition (see below, Definition 7) indexed by $\Omega_k$:

$$F_{\nu}^a \downarrow_{S_k \times S_{n-k} } = \bigoplus_{\lambda \in \Omega_k} V_{\nu, a}^{\lambda}\tag{1}$$

[Pál Hegedüs and Sai Praveen Madireddi, Some Properties of Generalized Foulkes Module, arXiv:2110.01055v2, §1, p. 1, equation (1) and §2, pp. 4–5, equation (5) after Definition 7.

The result is announced as (1), p. 1, for 0<k<n, and proved as (5), p. 5, after the range 1<k<ab on p. 4. The selected application has k=b and a,b≥2. The k=1 extension has the unique profile (1). Definition 7, p. 4, defines the generating set P_λ and the submodule V_{ν,a}^λ by taking the partition type of the intersections with {1,…,k}. The parts are the nonzero sizes, sorted. The full condition of being a subpartition of (a^b) also bounds the number of parts by b. Section 5, p. 9, identifies this as the Mackey decomposition.

For G=S_ab, K=S_k×S_(n−k), P=S_a^b and H=S_a≀S_b, use the classical James–Kerber intersection matrix at K\G/P, then prove that the quotient to K\G/H takes column-permutation orbits. The column sums are a and the row sums are k,n−k, so the sorted positive first-row entries determine the orbit. To match the source submodule with its Mackey summand, transport the complex group action and the inflated Specht module on its corresponding orbit. P is parabolic and H contains block permutations as well. The stabilizer argument for H appears in the dependency notes for Lemma 9.

The owner declarations were imported from the existing Lean 4.36.0-rc2 cache with mathlib 65d730f7150f21fdfa32f3e73a3f549c1f96a0e9. Their source files match the public pinned revision byte for byte. The four requested declarations use only propext, Classical.choice and Quot.sound. The owner supplied the local library. A public license was not identified in the reviewed README or top-level LICENSE URL. The checked types follow the supplier descriptions.

Proofs.GeneralizedMackeyDecomposition imports the declaration GeneralizedMackeyDecomposition. For ambient groups and given conjugated subgroup inclusions and double-coset representatives, it gives the equivariant bimodule splitting with explicit projections/inclusions and a natural induction–restriction Mackey isomorphism. It handles H directly once its quotient representatives and intersections are supplied. https://github.com/Alphabeta-Math/mackey-bimodule-diagrams-lean/blob/e365e037251b6961dd46aad7dd37066d28745dcf/Proofs/GeneralizedMackeyDecomposition.lean#L420-L521

Proofs.OrdinaryMackeyDecomposition imports OrdinaryMackeyDecomposition, a checked companion for ordinary restriction of induction. Choose the isomorphism for K,H≤G, then identify the index and summands with the source. https://github.com/Alphabeta-Math/mackey-bimodule-diagrams-lean/blob/e365e037251b6961dd46aad7dd37066d28745dcf/Proofs/OrdinaryMackeyDecomposition.lean#L372

Proofs.ParabolicDoubleCosetRepresentatives imports ParabolicDoubleCosetRepresentatives. It assumes positive, pairwise-disjoint blocks covering a finite carrier on both sides. It returns the equivalence with prescribed-margin matrices, the intersection-entry formula, and a representative using ranks in the two block partitions. Apply at (K,P). Quotient by columns as a separate finite group argument. https://github.com/Alphabeta-Math/mackey-bimodule-diagrams-lean/blob/e365e037251b6961dd46aad7dd37066d28745dcf/Proofs/ParabolicDoubleCosetRepresentatives.lean#L349-L374

@GeneralizedMackeyDecomposition : ∀ {U : Type u_1} [inst : Group U] (K H G : Subgroup U) (α β : U),
  let Kα := Subgroup.map (MulEquiv.toMonoidHom (MulAut.conj α)) K;
  let Hβ := Subgroup.map (MulEquiv.toMonoidHom (MulAut.conj β)) H;
  ∀ (hK : Kα ≤ G) (hH : Hβ ≤ G),
    have a := MackeyDiagrams.ConjEmbedding.ofConjugator α ⋯;
    have b := MackeyDiagrams.ConjEmbedding.ofConjugator β ⋯;
    have A := Subgroup.comap G.subtype Kα;
    have B := Subgroup.comap G.subtype Hβ;
    let J := DoubleCoset.Quotient ↑A ↑B;
    ∀ (σ : J → ↥G),
      (∀ (j : J), DoubleCoset.mk A B (σ j) = j) →
        let L := fun j => Kα ⊓ Subgroup.map (MulEquiv.toMonoidHom (MulAut.conj (↑(σ j) * β))) H;
        have l := fun j => MackeyDiagrams.ConjEmbedding.ofConjugator α⁻¹ ⋯;
        have r := fun j =>
          let s := σ j;
          MackeyDiagrams.ConjEmbedding.ofConjugator (β⁻¹ * (↑s)⁻¹) ⋯;
        let down := MackeyDiagrams.Word.down a;
        let up := MackeyDiagrams.Word.up b;
        let M := down.tensor up;
        let Mj := fun j => (MackeyDiagrams.Word.up (l j)).tensor (MackeyDiagrams.Word.down (r j));
        let W := M.basis;
        let Wj := fun j => (Mj j).basis;
        let V := W.carrier →₀ ℂ;
        let Vj := fun j => (Wj j).carrier →₀ ℂ;
        let groupAlgebra := MonoidAlgebra ℂ ↥G;
        have coordinates :=
          Finsupp.domLCongr (MackeyDiagrams.Generator.mixedEquiv a b) ≪≫ₗ (MonoidAlgebra.coeffLinearEquiv ℂ).symm;
        have groupAlgebraAction := fun g x =>
          (MonoidAlgebra.of ℂ ↥G) (a.toHom g.1) * x * (MonoidAlgebra.of ℂ ↥G) (b.toHom g.2)⁻¹;
        let Mod := fun S => ModuleCat (MonoidAlgebra ℂ ↥S);
        have Res := fun {S T} f => ModuleCat.restrictScalars (MonoidAlgebra.mapDomainAlgHom ℂ ℂ f.toHom).toRingHom;
        have Ind := fun {S T} f =>
          (Rep.ofModuleMonoidAlgebra.comp (Rep.indFunctor ℂ f.toHom)).comp Rep.toModuleMonoidAlgebra;
        have summand := fun j => (Res (r j)).comp (Ind (l j));
        (∀ (g : ↥K × ↥H) (x : V),
            coordinates ((MackeyDiagrams.Biset.actLinear ℂ W g) x) = groupAlgebraAction g (coordinates x)) ∧
          ∃ projection inclusion,
            have straight := (MackeyDiagrams.Diagram.id down).horizontal (MackeyDiagrams.Diagram.id up);
            have term := fun x j => ((projection j).vertical (inclusion j)).eval.toLinearMap x;
            (∃ (finite : ∀ (x : V), (Function.support (term x)).Finite),
                ∀ (x : V), straight.eval.toLinearMap x = ⋯.toFinset.sum (term x)) ∧
              (∀ (j : J), ((inclusion j).vertical (projection j)).eval = (MackeyDiagrams.Diagram.id (Mj j)).eval) ∧
                (∀ (i j : J),
                    i ≠ j →
                      ((inclusion i).vertical (projection j)).eval = (MackeyDiagrams.Diagram.zero (Mj i) (Mj j)).eval) ∧
                  (∃ e,
                      (∀ (x : V) (j : J), (e (coordinates x)) j = (projection j).eval.toLinearMap x) ∧
                        ∀ (g : ↥K × ↥H) (x : groupAlgebra) (j : J),
                          (e (groupAlgebraAction g x)) j = (MackeyDiagrams.Biset.actLinear ℂ (Wj j) g) ((e x) j)) ∧
                    Nonempty ((Ind b).comp (Res a) ≅ ∐ summand)
ParabolicDoubleCosetRepresentatives : ∀ (X : Finset ℕ) (r c : ℕ) (A : Fin r → Finset ↥X) (B : Fin c → Finset ↥X),
  (∀ (i : Fin r), (A i).Nonempty) →
    (∀ (j : Fin c), (B j).Nonempty) →
      (Pairwise fun i i' => Disjoint (A i) (A i')) →
        (Pairwise fun j j' => Disjoint (B j) (B j')) →
          (∀ (x : ↥X), ∃ i, x ∈ A i) →
            (∀ (x : ↥X), ∃ j, x ∈ B j) →
              let G := Equiv.Perm ↥X;
              have blockSym := fun S => Equiv.Perm.ofSubtype.range;
              have K := ⨆ i, blockSym (A i);
              have H := ⨆ j, blockSym (B j);
              let Mat :=
                { R // (∀ (i : Fin r), Finset.univ.sum (R i) = (A i).card) ∧ ∀ (j : Fin c), ∑ i, R i j = (B j).card };
              have rank := fun S x => ↑((S.orderIsoOfFin ⋯).symm x);
              ∃ classify,
                (∀ (σ : G) (i : Fin r) (j : Fin c),
                    ↑(classify (DoubleCoset.mk K H σ)) i j = (A i ∩ Finset.map (Equiv.toEmbedding σ) (B j)).card) ∧
                  ∀ (R : Mat),
                    ∃ σ,
                      DoubleCoset.mk K H σ = classify.symm R ∧
                        ∀ (i : Fin r) (j : Fin c) (x : ↥(A i)) (y : ↥(B j)),
                          σ ↑y = ↑x ↔ ∃ k, rank (A i) x = ∑ j' < j, ↑R i j' + ↑k ∧ rank (B j) y = ∑ i' < i, ↑R i' j + ↑k](https://arxiv.org/pdf/2110.01055v2#page=5)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

```lean
-- pending
```

Immediate internal dependencies: GeneralizedFoulkesPolytabloidModel.

Existing repository dependencies: none.

Immediate external dependencies: OwnerParabolicDoubleCosets, OwnerGeneralizedMackey, MathlibGroupAlgebraEquivalence, MathlibRepRes (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [proof](FoulkesParabolic/IntersectionProfileRestrictionDecomposition.lean), [compilation evidence](evidence/IntersectionProfileRestrictionDecomposition-compile.json).

## TwoElementTransversalMatchingBasis: Matching representatives and basis for the transversal at a = 2

Main result; pending.

### Article

It is clear that the set $\{T(\tau) \mid \tau \in \operatorname{Sym}(\{b+1, \ldots, 2b\})\}$ is a full set of representatives of the $S_b$ orbits of $H_b^2\cap P_{(1^b)}^2$. So $\{e_{t_{T(\tau)}} \mid \tau \in \operatorname{Sym}(\{b+1, \ldots, 2b\}),\, t\in\operatorname{SYT}(\nu)\}$ is a basis of $U_{\nu,2}$.

[Pál Hegedüs and Sai Praveen Madireddi, Some Properties of Generalized Foulkes Module, arXiv:2110.01055v2, §3, p. 5, unnumbered statement following Definition 8.

The representative T(τ) comes from Definition 8. Its blocks are the pairs {i,τ(b+i)} for 1≤i≤b. Each matching has exactly one such labeling, so the block-orbit representative basis follows from (5). This fixes the basis for the trace in Theorem 1 and the reference action in Lemma 9.](https://arxiv.org/pdf/2110.01055v2#page=5)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

```lean
-- pending
```

Immediate internal dependencies: IntersectionProfileRestrictionDecomposition.

Existing repository dependencies: none.

Immediate external dependencies: none declared (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [proof](FoulkesParabolic/TwoElementTransversalMatchingBasis.lean), [compilation evidence](evidence/TwoElementTransversalMatchingBasis-compile.json).

## TransversalInflationInduction: Transversal inflation and induction from the two-element case

Main result; pending.

### Article

Lemma 9. Let $a, b \in \mathbb{N}$, $\nu$ a partition of $b$. Then

$$U_{\nu, a} \cong \operatorname{Inf}_{S_b \times S_b}^{S_b \times (S_{a-1} \wr S_b)} U_{\nu, 2} \uparrow^{S_b \times S_{n-b}}\tag{6}$$

[Pál Hegedüs and Sai Praveen Madireddi, Some Properties of Generalized Foulkes Module, arXiv:2110.01055v2, §3, pp. 5–6, Lemma 9, equation (6).

In the surrounding §3, k=b and a,b≥2 with n=ab over ℂ. Removing one selected letter from each block leaves an ordered (a−1)-block partition of the complement. An element of K∩gHg⁻¹ induces a block permutation that preserves the row-intersection sizes in each column. Conversely choose bijections between equal-sized cells to realize any such column permutation. The kernel is K∩gPg⁻¹, the product of symmetric groups in the intersection cells. On the transversal this yields the diagonal compatibility of the two S_b actions and the residual quotient action in (6). Lemmas 5 and 6 give the inflation and induction arguments. Only the second factor changes in the induction step.

Proofs.FiniteParabolicIntersectionBlocks imports FiniteParabolicIntersectionBlocks. For two finite families of nonempty disjoint blocks with the same finite union in ℕ, it equates the meet of the block subgroups in Perm ℕ to the supremum of the intersections' block subgroups. Transport to the supported permutations of the finite carrier and use the formula for the kernel of the full stabilizer. https://github.com/Alphabeta-Math/mackey-bimodule-diagrams-lean/blob/e365e037251b6961dd46aad7dd37066d28745dcf/Proofs/FiniteParabolicIntersectionBlocks.lean#L34-L45

@FiniteParabolicIntersectionBlocks : ∀ {ι : Type u_1} {κ : Type u_2} [Finite ι] [Finite κ] (X : Finset ℕ)
  (A : ι → Finset ℕ) (B : κ → Finset ℕ),
  (∀ (i : ι), (A i).Nonempty) →
    (∀ (j : κ), (B j).Nonempty) →
      (Pairwise fun i i' => Disjoint (A i) (A i')) →
        (Pairwise fun j j' => Disjoint (B j) (B j')) →
          (∀ (n : ℕ), n ∈ X ↔ ∃ i, n ∈ A i) →
            (∀ (n : ℕ), n ∈ X ↔ ∃ j, n ∈ B j) →
              have blockSym := fun S => Equiv.Perm.ofSubtype.range;
              (⨆ i, blockSym (A i)) ⊓ ⨆ j, blockSym (B j) = ⨆ i, ⨆ j, blockSym (A i ∩ B j)](https://arxiv.org/pdf/2110.01055v2#page=5)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

```lean
-- pending
```

Immediate internal dependencies: GeneralizedFoulkesPolytabloidModel, IntersectionProfileRestrictionDecomposition, TwoElementTransversalMatchingBasis.

Existing repository dependencies: none.

Immediate external dependencies: OwnerFiniteIntersectionBlocks, MathlibRepRes, MathlibRepInd, MathlibRepIndResHomEquiv, MathlibSemidirectProjection (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [proof](FoulkesParabolic/TransversalInflationInduction.lean), [compilation evidence](evidence/TransversalInflationInduction-compile.json).

## TwoElementTransversalCharacter: The character of the two-element transversal

Main result; pending.

### Article

Denote by $G_1=\operatorname{Sym}\{1,\ldots,b\} $ and $G_2=\operatorname{Sym}{\{b +1,\ldots, 2b\}}$, both isomorphic to $S_b$. Recall that a basis of $U=U_{\nu, 2}$ is $\{e_{t_{T(\tau)}} \mid \tau \in G_2,\,t\in\operatorname{SYT}(\nu)\}$.

We determine the values of the $G_1\times G_2$-character $\chi$ of $U$ which then helps us to identify the decomposition of $U$ into irreducible modules. Let $\chi^{\nu}$ denote the irreducible character of the Specht module $S^{\nu}$. We claim that for $(g_1,g_2)\in G_1\times G_2$

$$\chi(g_1,g_2)=\begin{cases}0,&\text{if } g_1,g_2\text{ are of different cycle structure;}\\ |C_{S_b}(g_1)|\chi^\nu(g_1),&\text{if } g_1,g_2\text{ are of the same cycle structure.}\end{cases}$$

[Pál Hegedüs and Sai Praveen Madireddi, Some Properties of Generalized Foulkes Module, arXiv:2110.01055v2, §3, p. 6, unnumbered character claim in the proof of Theorem 1.

Here U=U_{ν,2}. Reindex the distinct symmetric groups by shifting the labels b positions. The trace has contributions only from fixed matching indices. The conjugators for a fixed pair are empty for different cycle types and form a centralizer torsor for equal types. Use Mathlib's Equiv.Perm.isConj_iff_cycleType_eq to connect the conjugacy condition with the printed formula. The character identity is the input to the pairings that give (3).](https://arxiv.org/pdf/2110.01055v2#page=6)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

```lean
-- pending
```

Immediate internal dependencies: TwoElementTransversalMatchingBasis, GeneralizedFoulkesPolytabloidModel.

Existing repository dependencies: none.

Immediate external dependencies: MathlibTraceInFiniteBasis, MathlibPermutationCycleConjugacy (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [proof](FoulkesParabolic/TwoElementTransversalCharacter.lean), [compilation evidence](evidence/TwoElementTransversalCharacter-compile.json).

## TransversalRestrictionDecomposition: The generalized Foulkes transversal decomposition

Main result; pending.

### Article

Theorem 1. Let $k=b$ and as above, $U_{\nu,a}=V_{\nu,a}^{(1^b)}$. Then

$$U_{\nu, a} \cong \bigoplus_{\mu,\lambda\vdash b} c_{\mu, \lambda}^{\nu} S^{\mu} \times F_{\lambda}^{a-1}.\tag{2}$$

In particular, for $a=2$

$$U_{\nu, 2} \cong \bigoplus_{\mu,\lambda\vdash b} c_{\mu, \lambda}^{\nu} S^{\mu} \times S^{\lambda}.\tag{3}$$

[Pál Hegedüs and Sai Praveen Madireddi, Some Properties of Generalized Foulkes Module, arXiv:2110.01055v2, §1, p. 2, Theorem 1, equations (2) and (3).

In the surrounding text n=ab, the coefficients are complex, ν,μ,λ⊢b, and c^ν_{μ,λ} is the multiplicity of S^ν in the internal S_b tensor product S^μ⊗S^λ. The product in the decomposition is exterior. The selected proof uses the matching basis and trace for a=2, the exhaustion by outer-product simples, and the induction after inflation in Lemma 9. For a=2 the identity F^1_λ=S^λ is the introductory convention. Use Schur and Maschke to turn character pairings into multiplicities. In a symmetric group inverse elements are conjugate.

Cached mathlib is Apache-2.0. Rep.ind, Rep.res, Rep.indResHomEquiv, Rep.indResAdjunction and Rep.coinvariantsTensorIndIso are in RepresentationTheory/Induced.lean and Rep/Res.lean. The induction–restriction equivalence is Frobenius reciprocity for morphisms. Representation.ofMulAction constructs permutation representations, Representation.tprod builds tensor products after pulling back along the two projections, and Maschke supplies semisimplicity in characteristic zero. FDRep.scalar_product_char_eq_finrank_equivariant and FDRep.char_orthonormal are in Character.lean. Finite group and invertible group order are needed in both results, and the latter also requires an algebraically closed coefficient field and simple representations. Use the inverse argument in the character pairing. Equiv.Perm.isConj_iff_cycleType_eq is in GroupTheory/Perm/Cycle/Type.lean. SemidirectProduct, PiTensorProduct.map and PiTensorProduct.reindex are available. RegularWreathProduct is indexed by the underlying outer group and is therefore a different action from S_b on b positions. The permutation wreath requires the action on Fin b and its embedding as the block stabilizer. Wreath tensor powers would require a representation law combining the factorwise maps and reindexing by the semidirect action. That construction is an optional route, since the module in this source inflates a top Specht module with trivial base. Cached Mathlib Young diagram and semistandard-tableau files were inspected and Lean source searched for Specht, polytabloids and Garnir. A symmetric-group Specht API, standard polytabloid spanning and the general vertical-strip induction theorem were not located there. https://github.com/leanprover-community/mathlib4/tree/65d730f7150f21fdfa32f3e73a3f549c1f96a0e9/Mathlib/RepresentationTheory](https://arxiv.org/pdf/2110.01055v2#page=2)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

```lean
-- pending
```

Immediate internal dependencies: YoungSubgroupSimpleOuterProducts, TransversalInflationInduction, TwoElementTransversalCharacter.

Existing repository dependencies: none.

Immediate external dependencies: MathlibTensorRepresentation, MathlibTensorCharacter, MathlibCharacterHomDimension, MathlibCharacterConjugacy, MathlibPermutationCycleConjugacy, MathlibPermutationInverseCycleType, MathlibConjugacyClassIndex, MathlibSubgroupIndexCardinality, MathlibMaschkeSemisimplicity, MathlibRepIndResAdjunction, MathlibLeftAdjointColimits (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [proof](FoulkesParabolic/TransversalRestrictionDecomposition.lean), [compilation evidence](evidence/TransversalRestrictionDecomposition-compile.json).

## OrdinaryFoulkesTransversalDecomposition: The ordinary Foulkes transversal decomposition

Main result; pending.

### Article

Corollary 2. Let $a,b \in \mathbb{N}$. The $(1^b)$-summand of the Foulkes module $F_{(b)}^a$ restricted to $S_b\times S_{n-b}$ is

$$U_{(b), a} \cong \bigoplus_{\lambda \vdash b} S^{\lambda} \times F_\lambda^{a-1}$$

In particular, for $a = 2$

$$U_{(b), 2} \cong \bigoplus_{\lambda \vdash b} S^{\lambda} \times S^{\lambda}$$

[Pál Hegedüs and Sai Praveen Madireddi, Some Properties of Generalized Foulkes Module, arXiv:2110.01055v2, §1, p. 2, Corollary 2.

This is the ordinary-module specialization indexed by the trivial top Specht module. Use Theorem 1 and self-duality of the complex Specht modules to reduce the Kronecker coefficient with output (b) to δ_{μ,λ}. The ambient restriction hypothesis is k=b<n, with a,b≥2 in the source construction. The decomposition concerns the transversal summand.

Both the complete arXiv v2 article and the Left to Solve target page and agent brief were read. The latter identifies the open general Specht decomposition for a,b>3. The owner specifies a uniform genuinely positive combinatorial rule. Frobenius reciprocity identifies the target multiplicity with the dimension of the H-fixed Specht space. Computing it by a uniformly positive combinatorial rule requires understanding the Specht relations in coordinates. This remains open for the full parameter and shape range. The sign-slice and column-extension results supply some cases. General signed formulas and restricted-shape or stable-range positive rules leave the general gap. Questions 14 and 15 are outside the selected chain. https://lefttosolve.com/p/arxiv-2110.01055

Two introductory defects, p. 1, are recorded as source annotations. The printed second equality is $$F_2^a = \bigoplus_{\substack{\lambda \vdash 2a\\ \lambda_1+\lambda_2=2a }} S^{\lambda}.$$ The corrected sum is $\bigoplus_{r=0}^{\lfloor a/2\rfloor} S^{(2a-2r,2r)}$, with a zero second part omitted. At a=2 the true dimension is 3, and the displayed summands total 6. The sentence in the following paragraph reads “Foulkes [2] conjectured that if $a \leq b$ then $F_b^a$ can be embedded in $F_a^b$, for $a=2$ this is an immediate consequence of Thrall's result.” With the paper's convention the conjecture asks for $F_a^b$ to embed in $F_b^a$ for $a\leq b$. At (a,b)=(2,3) the printed domain and codomain have dimensions 15 and 10 respectively. The public defects page returned HTTP 404. The supplied report foulkes-open-status-20261130.json was read.](https://arxiv.org/pdf/2110.01055v2#page=2)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

```lean
-- pending
```

Immediate internal dependencies: TransversalRestrictionDecomposition.

Existing repository dependencies: none.

Immediate external dependencies: MathlibCharacterOrthogonality, MathlibCharacterConjugacy, MathlibPermutationCycleConjugacy, MathlibPermutationInverseCycleType, MathlibTensorCharacter (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [proof](FoulkesParabolic/OrdinaryFoulkesTransversalDecomposition.lean), [compilation evidence](evidence/OrdinaryFoulkesTransversalDecomposition-compile.json).

## SignConstituentsSupportedOnTransversal: Sign-factor constituents are supported on the transversal

Main result; pending.

### Article

Lemma 10. The multiplicity of $S^{(1^b)} \times S^{\mu}$ in $F_{\nu}^{a}$ is equal to the multiplicity of $S^{(1^b)} \times S^{\mu}$ in $U_{\nu, a}$.

[Pál Hegedüs and Sai Praveen Madireddi, Some Properties of Generalized Foulkes Module, arXiv:2110.01055v2, §4, p. 7, Lemma 10.

The proof uses the restriction of F^a_ν to S_b×S_(ab−b), which is implicit in the printed lemma. In any other intersection profile, two marked letters lie in one block. Their transposition fixes the fiber of the chosen nonzero coefficient. The orbit support from Lemma 6 and the decomposition (5) make the coefficient argument valid. Over ℂ a fixed nonzero coefficient cannot also be negated.](https://arxiv.org/pdf/2110.01055v2#page=7)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

```lean
-- pending
```

Immediate internal dependencies: GeneralizedFoulkesPolytabloidModel, IntersectionProfileRestrictionDecomposition.

Existing repository dependencies: none.

Immediate external dependencies: none declared (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [proof](FoulkesParabolic/SignConstituentsSupportedOnTransversal.lean), [compilation evidence](evidence/SignConstituentsSupportedOnTransversal-compile.json).

## RestrictedSignFactorMultiplicity: The multiplicity of a sign-factor constituent in the restriction

Main result; pending.

### Article

Corollary 11. The multiplicity of $S^{(1^b)} \times S^{\mu}$ in $F_\nu^a \downarrow_{S_b \times S_{ab -b}}$ is the same as the multiplicity of $S^\mu$ in $F_{\nu^\perp}^{a-1}$.

[Pál Hegedüs and Sai Praveen Madireddi, Some Properties of Generalized Foulkes Module, arXiv:2110.01055v2, §4, p. 8, Corollary 11.

Combine Lemma 10 and Theorem 1. Twisting a complex Specht module by sign conjugates its partition. The source uses ν⊥ for the conjugate of ν⊢b. The second factor has μ⊢(a−1)b. When ν=(1^b), the right-hand multiplicity is in the ordinary Foulkes module. This sign slice supplies the restriction side of Corollary 13.](https://arxiv.org/pdf/2110.01055v2#page=8)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

```lean
-- pending
```

Immediate internal dependencies: SignConstituentsSupportedOnTransversal, TransversalRestrictionDecomposition.

Existing repository dependencies: none.

Immediate external dependencies: MathlibSpechtSchurDimensions (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [proof](FoulkesParabolic/RestrictedSignFactorMultiplicity.lean), [compilation evidence](evidence/RestrictedSignFactorMultiplicity-compile.json).

## RegularInflationInductionYoungPermutation: Induction of the inflated regular module gives a Young permutation module

Main result; pending.

### Article

Lemma 12. Let $a, b \in \mathbb{N}$. Then

$$\operatorname{Inf}_{S_b}^{S_a \wr S_b} M^{(1^b)} \uparrow^{S_{ab}} \cong M^{(a^b)}.$$

[Pál Hegedüs and Sai Praveen Madireddi, Some Properties of Generalized Foulkes Module, arXiv:2110.01055v2, §4, p. 8, Lemma 12.

The preceding paragraph defines M^μ to be induction of the trivial representation of the Young subgroup S_μ. In particular M^(1^b) is the regular module of S_b. Inflation identifies this with induction of the trivial module from P=S_a^b to H=S_a≀S_b. Induction in stages gives the ordered-block permutation module on G/P, and the tabloid basis gives the source identification. Together with the embedding of each complex Specht module in the regular representation, this supplies equation (9).](https://arxiv.org/pdf/2110.01055v2#page=8)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

```lean
-- pending
```

Immediate internal dependencies: none.

Existing repository dependencies: none.

Immediate external dependencies: MathlibRepInd, MathlibRepRes, MathlibSemidirectProjection, MathlibQuotientOfKernel, MathlibRepIndResAdjunction, MathlibComposeAdjunctions, MathlibUniqueLeftAdjoint, MathlibRepOfMulAction (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [proof](FoulkesParabolic/RegularInflationInductionYoungPermutation.lean), [compilation evidence](evidence/RegularInflationInductionYoungPermutation-compile.json).

## GeneralizedFoulkesConstituentRowBound: The generalized Foulkes embedding and constituent row bound

Main result; pending.

### Article

By the definition of the generalized Foulkes module and by Lemma 12,

$$F_{\nu}^a =\operatorname{Inf}_{S_b}^{S_a \wr S_b} S^{\nu} \uparrow^{S_{ab}}\text{ embeds into }\operatorname{Inf}_{S_b}^{S_a \wr S_b} M^{(1^b)} \uparrow^{S_{ab}}\cong M^{(a^b)}.\tag{9}$$

Since for all simple constituents $S^\lambda$ of $M^{(a^b)}$, $\lambda$ has at most $b$ parts, this also holds for $F_{\nu}^a$.

[Pál Hegedüs and Sai Praveen Madireddi, Some Properties of Generalized Foulkes Module, arXiv:2110.01055v2, §4, p. 8, equation (9) and the first sentence following it in the proof of Corollary 13.

Lemma 12 identifies the ordered-block Young permutation module. Young's rule forces each constituent shape to dominate (a^b). At the b-th partial sum this gives at most b parts. This bound applies to the ordinary module and to both twists in the use of Corollary 13. The candidate finrank_hom_eq_kostkaNumber is in the inspected SymmetricGroupRep Kostka.lean, with compatibility and direct reuse still unverified.](https://arxiv.org/pdf/2110.01055v2#page=8)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

```lean
-- pending
```

Immediate internal dependencies: RegularInflationInductionYoungPermutation, StandardSpechtPolytabloidBasis.

Existing repository dependencies: none.

Immediate external dependencies: MathlibMaschkeSplitInjection, MathlibGroupAlgebraEquivalence (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [proof](FoulkesParabolic/GeneralizedFoulkesConstituentRowBound.lean), [compilation evidence](evidence/GeneralizedFoulkesConstituentRowBound-compile.json).

## VerticalStripInductionWithinRowBound: The vertical-strip induction constituent within the row bound

Main result; pending.

### Article

By the Littlewood-Richardson Principle, [8, Theorem 16.4], all the constituents of $S^{(1^b)} \times S^{\mu} \uparrow^{S_{(a+1)b}}$ have more than $b$ parts except for $S^{\mu + (1^b)}$ which occurs with multiplicity $1$.

[Pál Hegedüs and Sai Praveen Madireddi, Some Properties of Generalized Foulkes Module, arXiv:2110.01055v2, §4, p. 8, unnumbered Littlewood–Richardson specialization in the proof of Corollary 13.

Here μ⊢ab with at most b parts for the stated exception, as used with the row bound in this proof. The vertical-strip Pieri rule adds b boxes in distinct rows. Among shapes of at most b rows the result must add one to each of the first b rows and hence has multiplicity one. With μ already longer than b, this induction has no constituents within the bound. This is the substantial external Littlewood–Richardson step in the source chain.](https://arxiv.org/pdf/2110.01055v2#page=8)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

```lean
-- pending
```

Immediate internal dependencies: none.

Existing repository dependencies: none.

Immediate external dependencies: MathlibRepInd, MathlibTensorRepresentation (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [proof](FoulkesParabolic/VerticalStripInductionWithinRowBound.lean), [compilation evidence](evidence/VerticalStripInductionWithinRowBound-compile.json).

## FoulkesColumnExtensionMultiplicity: Multiplicity preservation under a full-column extension and top twist

Main result; pending.

### Article

Corollary 13. Let $\mu^\prime = \mu + (1^b)$. The multiplicity of $S^{\mu^\prime}$ in $F_{\nu^{\perp}}^{a + 1}$ is the same as the multiplicity of $S^{\mu}$ in $F_{\nu}^{a}$.

[Pál Hegedüs and Sai Praveen Madireddi, Some Properties of Generalized Foulkes Module, arXiv:2110.01055v2, §4, p. 8, Corollary 13.

Use Corollary 11, the constituent bound, the vertical-strip specialization and Frobenius reciprocity Rep.indResHomEquiv. The partitions have μ⊢ab and ν⊢b, and (1^b) is added componentwise, including zero parts as needed. To reduce a multiplicity in the ordinary F^{a+1}_(b) at a shape of exactly b rows, remove the first column and take ν=(1^b). This step alternates the ordinary and sign-twisted modules and gives a partial reduction whenever the current shape has a full b-row column. Shapes with fewer than b rows can still have nonzero multiplicities. A uniform positive count for the full open target remains to be found.](https://arxiv.org/pdf/2110.01055v2#page=8)

### Alphabeta Math

No Alphabeta Math source recorded.

### Lean statement

```lean
-- pending
```

Immediate internal dependencies: RestrictedSignFactorMultiplicity, GeneralizedFoulkesConstituentRowBound, VerticalStripInductionWithinRowBound.

Existing repository dependencies: none.

Immediate external dependencies: MathlibRepIndResHomEquiv, MathlibMaschkeSemisimplicity, MathlibSpechtSchurDimensions (see [ledger](EXTERNAL_PROOFS.md)); mathlib is imported as the base library.

Files: [proof](FoulkesParabolic/FoulkesColumnExtensionMultiplicity.lean), [compilation evidence](evidence/FoulkesColumnExtensionMultiplicity-compile.json).

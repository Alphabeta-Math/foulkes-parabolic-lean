import TauCeti.RepresentationTheory.Symmetric.FrobeniusCharacteristic
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Bialternant
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Branching
import TauCeti.RepresentationTheory.Induction.Permutation
import TauCeti.RepresentationTheory.Induction.FiniteDimensional.Adjunction
import TauCeti.GroupTheory.Perm.WreathProduct.Basic
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.DoubleCoset
import Mathlib.CategoryTheory.Linear.Basic
#check LinearEquiv.toFDRepIso
#check FDRep.ofShrinkEquiv
#check TauCeti.indFDRepForgetEquiv
#check TauCeti.indTrivialEquiv
#check Representation.Equiv.toLinearEquiv
#check CategoryTheory.Linear.homCongr
#check TauCeti.WreathProduct.mem_range_imprimitiveToPerm_iff
#check TauCeti.WreathProduct.imprimitiveToPerm_apply
#check MulAction.orbitEquivQuotientStabilizer
#check TauCeti.ClassFunction.characterPairing_ofFDRep
#check TauCeti.ClassFunction.characterPairing_ofFDRep_eq_finrank
#check TauCeti.ClassFunction.characterPairing_symm
#check FDRep.indResFDRepHomEquiv
#check FDRep.resIndFDRepHomEquiv
#check Representation.char_iso
#check FDRep.char_iso
#check TauCeti.char_ofMulAction
#check MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group
#check MulAction.fixedBy_inv
#check DoubleCoset.mk
#check TauCeti.sum_characterPairing_smul_schurPoly
#check TauCeti.psumPart_partition_eq_sum_prod_X
#check TauCeti.coeff_psumPart_partition
#check TauCeti.card_fixedPoints_quotient_fiberSubgroup
#check TauCeti.exists_forall_card_filter_eq
#check TauCeti.mem_fiberSubgroup
#check TauCeti.fiberSubgroupMulEquivPiPerm
#check TauCeti.aeval_snoc_zero_diagramSchurPoly
#check TauCeti.schurPoly_eq_rename
#check TauCeti.rename_diagramSchurPoly
#check TauCeti.schurPolyBasis_repr_of_coe_eq_sum
#check TauCeti.schurPoly_eq_zero_of_card_lt
#check TauCeti.schurPoly_mul_alternant
#check TauCeti.coeff_alternant
#check TauCeti.coeff_alternant_of_injective
#check YoungDiagram.strictAnti_betaNumber
#check YoungDiagram.eq_of_betaNumber_eq
#check YoungDiagram.colLen_zero_ofPartition
#check YoungDiagram.rowLen_ofPartition
#check TauCeti.YoungTableau.tabloid_relabel
#check TauCeti.YoungTableau.smul_tabloid_injective
#check TauCeti.YoungTableau.polytabloid_eq_single_of_colSubgroup_eq_bot
#check TauCeti.spechtModule
#check TauCeti.spechtModuleℂ
#check Equiv.Perm.sign_eq_prod_prod_Ioi
#check Equiv.Perm.sign_permCongr
#check MvPolynomial.coeff_mul_monomial'
#print axioms TauCeti.psumPart_partition_eq_sum_prod_X
#print axioms TauCeti.card_fixedPoints_quotient_fiberSubgroup
#print axioms TauCeti.exists_forall_card_filter_eq
#print axioms TauCeti.schurPolyBasis_repr_of_coe_eq_sum
#print axioms TauCeti.aeval_snoc_zero_diagramSchurPoly
#print axioms LinearEquiv.toFDRepIso

import CapelliEvaluationBase

open MolevCapelliEvaluationSupport

#check (∀ {n : Nat} {V : Type*} [AddCommGroup V] [Module Complex V],
  MolevCapelliRaiseLowerEvaluationType (n := n) (V := V))
#check Matrix.lie_single_single
#check LieHom.map_lie
#check Finset.mem_powerset
#check Finset.powerset_insert
#check Finset.mem_sort
#check Finset.sort_cons

#print axioms Matrix.lie_single_single
#print axioms Equiv.Perm.mem_sumCongrHom_range_of_perm_mapsTo_inl
#print axioms rank_two_evaluation
#print axioms columnMinor_adjacent_swap
#print axioms move_capelli_column
#print axioms cut_capelli_at_weight
#print axioms positive_through_column_word
#print axioms positive_through_row_word
#print axioms symmetric_shifts
#print axioms lowered_weight_at_cut
#print axioms commute_lowerer_with_prefix
#print axioms ordered_word_apply_filter
#print axioms assemble_evaluations

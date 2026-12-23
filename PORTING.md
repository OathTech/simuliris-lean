# Source correspondence

Paths and line numbers refer to
[theories at 669e5f6](https://gitlab.mpi-sws.org/iris/simuliris/-/tree/669e5f660909ab8e676708bc67cdea4c8d5d1ce9/theories).
The 171 Lean modules in the [coverage table](#coverage) follow their
Rocq sources in order. The other files under `Simuliris/` provide
support for Iris and std++ or group imports by topic.
Search for the qualified `rocq_alias` to locate a declaration. The aliases
include the package and file path to distinguish repeated local names.
Review the stated assumptions, proof steps and consumer as well as the
alias. The test modules contain usage checks, separate from port coverage.

To inspect the full binder order, compare `Set Printing All.` followed
by `Check @name.` in Rocq with `#check @name` in Lean. In particular,
section variables appear before the local binders, even on opaque
definitions. Lean uses implicit arguments for terms recovered by
unification where the source proof uses `eapply` or `iApply`. The
application with `@` exposes those arguments (exception 2).
`ThreadId`, `TPool` and SimuLang's `FName` abbreviate the types of
thread indices, lists of expressions and function names. The source
can infer different spellings for adjacent binders. For example,
`na_alt_exec_pure` in `simulang/na_inv/na_locs.v` takes an index of
type `nat` and an owner of type `thread_id`.

For a first review, start at the [paper results](PAPERS.md), the
[inventory](#coverage), the [notation index](#reading-rocq-names)
or the [adequacy argument](#simulationadequacyv).

The exception numbers distinguish upstream corrections (1), changes of
encoding required by Lean (2), client requirements (3) and specializations
due to gaps in Iris-Lean (4). The upstream corrections affect
[SimuLang application](#simulangproofmodev),
[retag context search](#stacked_borrowstacticsv-defsv-steps_foreachv-steps_listv-and-steps_accessv)
and
[`discr_source` in both borrow models](#stacked_borrowsproofmodev).
The other recorded exceptions are 2 and 4. See the
[review brief](review/DISCUSSION.md) for the client examples that
exposed and now exercise the repairs to metadata, tactics and instance
inference. The step-index restrictions are localized in [Sim and SimE](#simulationsimulationv),
[SimuLang's paired-list laws](#simulangbasev-and-simulanglocationsv)
and the [Stacked](#stacked_borrowstkmap_viewv) and
[Tree](#tree_borrowstkmap_viewv) Borrows tag-map algebras.

## Coverage

| Rocq file | Lean module under Simuliris | Last declaration |
| --- | --- | --- |
| logic/satisfiable.v | [Logic.Satisfiable](Simuliris/Logic/Satisfiable.lean) | isat_later_false |
| simulation/language.v | [Simulation.Language](Simuliris/Simulation/Language.lean) | thread_id_equiv |
| simulation/fairness.v | [Simulation.Fairness](Simuliris/Simulation/Fairness.lean) | fair_div_traditional_coind |
| simulation/behavior.v | [Simulation.Behavior](Simuliris/Simulation/Behavior.lean) | prog_ref_trans |
| simulang/base.v | [SimuLang.Base](Simuliris/SimuLang/Base.lean) | big_sepL2_to_sepL_r |
| simulang/locations.v | [SimuLang.Locations](Simuliris/SimuLang/Locations.lean) | Loc_add |
| simulang/lang.v | [SimuLang.Lang](Simuliris/SimuLang/Lang.lean) | simp_lang |
| simulang/wf.v | [SimuLang.Wf](Simuliris/SimuLang/Wf.lean) | expr_gen_ctx_wf_fill |
| simulation/simulation.v | [Simulation.Simulation](Simuliris/Simulation/Simulation.lean) | SimE |
| simulation/slsls.v | [Simulation.Slsls](Simuliris/Simulation/Slsls.lean) | target_red_wand and instance hints |
| simulation/lifting.v | [Simulation.Lifting](Simuliris/Simulation/Lifting.lean) | sim_lift_base_coind' |
| simulang/notation.v | [SimuLang.Notation](Simuliris/SimuLang/Notation.lean) | both option match orders |
| simulang/gen_val_rel.v | [SimuLang.GenValRel](Simuliris/SimuLang/GenValRel.lean) | gen_val_rel_inj |
| simulang/behavior.v | [SimuLang.Behavior](Simuliris/SimuLang/Behavior.lean) | ctx_ref_refl |
| simulation/gen_log_rel.v | [Simulation.GenLogRel](Simuliris/Simulation/GenLogRel.lean) | gen_log_rel_subst |
| simulation/closed_sim.v | [Simulation.ClosedSim](Simuliris/Simulation/ClosedSim.lean) | open_to_closed_call |
| simulation/fairness_adequacy.v | [Simulation.FairnessAdequacy](Simuliris/Simulation/FairnessAdequacy.lean) | sim_pool_preserves_fair_termination |
| simulation/adequacy.v | [Simulation.Adequacy](Simuliris/Simulation/Adequacy.lean) | slsls_adequacy |
| simulang/tactics.v | [SimuLang.Tactics](Simuliris/SimuLang/Tactics.lean) | solve_is_closed |
| simulang/class_instances.v | [SimuLang.ClassInstances](Simuliris/SimuLang/ClassInstances.lean) | pure_match_inr |
| simulang/logical_heap.v | [SimuLang.LogicalHeap](Simuliris/SimuLang/LogicalHeap.lean) | heap_init |
| base_logic/gen_sim_prog.v | [BaseLogic.GenSimProg](Simuliris/BaseLogic/GenSimProg.lean) | gen_sim_prog_init |
| simulang/primitive_laws.v | [SimuLang.PrimitiveLaws](Simuliris/SimuLang/PrimitiveLaws.lean) | sim_rec_rec |
| simulang/proofmode.v | [SimuLang.Proofmode](Simuliris/SimuLang/Proofmode.lean) | log_rel |
| simulang/log_rel_structural.v | [SimuLang.LogRelStructural](Simuliris/SimuLang/LogRelStructural.lean) | sim_refl |
| base_logic/gen_sim_heap.v | [BaseLogic.GenSimHeap](Simuliris/BaseLogic/GenSimHeap.lean) | gen_sim_heap_init |
| simulang/heapbij.v | [SimuLang.Heapbij](Simuliris/SimuLang/Heapbij.lean) | heapbij_block_size_ne |
| simulang/globalbij.v | [SimuLang.Globalbij](Simuliris/SimuLang/Globalbij.lean) | log_rel_global_var |
| simulang/simple_inv/inv.v | [SimuLang.SimpleInv.Inv](Simuliris/SimuLang/SimpleInv/Inv.lean) | sim_free |
| simulang/hoare.v | [SimuLang.Hoare](Simuliris/SimuLang/Hoare.lean) | source triple notation |
| simulang/gen_refl.v | [SimuLang.GenRefl](Simuliris/SimuLang/GenRefl.lean) | log_rel_val |
| simulang/gen_adequacy.v | [SimuLang.GenAdequacy](Simuliris/SimuLang/GenAdequacy.lean) | simplang_adequacy |
| simulang/pure_refl.v | [SimuLang.PureRefl](Simuliris/SimuLang/PureRefl.lean) | pure_log_rel_structural |
| simulang/simple_inv/refl.v | [SimuLang.SimpleInv.Refl](Simuliris/SimuLang/SimpleInv/Refl.lean) | log_rel_func |
| simulang/simple_inv/adequacy.v | [SimuLang.SimpleInv.Adequacy](Simuliris/SimuLang/SimpleInv/Adequacy.lean) | log_rel_adequacy |
| simulang/simple_inv/examples/paper.v | [SimuLang.SimpleInv.Examples.Paper](Simuliris/SimuLang/SimpleInv/Examples/Paper.lean) | ex_2_4_ctx |
| simulang/na_inv/na_locs.v | [SimuLang.NaInv.NaLocs](Simuliris/SimuLang/NaInv/NaLocs.lean) | na_locs_in_L_extend |
| simulang/na_inv/inv.v | [SimuLang.NaInv.Inv](Simuliris/SimuLang/NaInv/Inv.lean) | sim_bij_freeable_ne |
| simulang/na_inv/refl.v | [SimuLang.NaInv.Refl](Simuliris/SimuLang/NaInv/Refl.lean) | log_rel_func |
| simulang/na_inv/adequacy.v | [SimuLang.NaInv.Adequacy](Simuliris/SimuLang/NaInv/Adequacy.lean) | log_rel_adequacy |
| simulang/na_inv/readonly_refl.v | [SimuLang.NaInv.ReadonlyRefl](Simuliris/SimuLang/NaInv/ReadonlyRefl.lean) | readonly_log_rel_structural |
| simulang/na_inv/examples/paper.v | [SimuLang.NaInv.Examples.Paper](Simuliris/SimuLang/NaInv/Examples/Paper.lean) | hoist_load_both_ctx |
| playground/fixpoints.v | [Playground.Fixpoints](Simuliris/Playground/Fixpoints.lean) | gfp_mono |
| playground/language.v | [Playground.Language](Simuliris/Playground/Language.lean) | fair_div_iff |
| playground/pure_threadpool_sim.v | [Playground.PureThreadpoolSim](Simuliris/Playground/PureThreadpoolSim.lean) | sim_expr_all_preserves_fair_termination |
| simulang/examples/sum.v | [SimuLang.Examples.Sum](Simuliris/SimuLang/Examples/Sum.lean) | client_sim |
| simulang/na_inv/examples/data_races.v | [SimuLang.NaInv.Examples.DataRaces](Simuliris/SimuLang/NaInv/Examples/DataRaces.lean) | hoist_load_unknown_ctx |
| simulang/na_inv/examples/remove_alloc.v | [SimuLang.NaInv.Examples.RemoveAlloc](Simuliris/SimuLang/NaInv/Examples/RemoveAlloc.lean) | remove_alloc_sim |
| simulang/na_inv/examples/program_transformations_in_weak_memory_models.v | [SimuLang.NaInv.Examples.ProgramTransformationsInWeakMemoryModels](Simuliris/SimuLang/NaInv/Examples/ProgramTransformationsInWeakMemoryModels.lean) | R_RW_sim |
| simulang/na_inv/examples/derived.v | [SimuLang.NaInv.Examples.Derived](Simuliris/SimuLang/NaInv/Examples/Derived.lean) | sim_exploit_release |
| simulang/simple_inv/examples/heap_test.v | [SimuLang.SimpleInv.Examples.HeapTest](Simuliris/SimuLang/SimpleInv/Examples/HeapTest.lean) | bij_test.test_bij_free |
| simulang/simple_inv/examples/reorder_malloc.v | [SimuLang.SimpleInv.Examples.ReorderMalloc](Simuliris/SimuLang/SimpleInv/Examples/ReorderMalloc.lean) | alloc2_reorder_ctx |
| simulang/simple_inv/examples/while.v | [SimuLang.SimpleInv.Examples.While](Simuliris/SimuLang/SimpleInv/Examples/While.lean) | loop_rec' |
| simulang/simple_inv/examples/derived.v | [SimuLang.SimpleInv.Examples.Derived](Simuliris/SimuLang/SimpleInv/Examples/Derived.lean) | sim_free_public |
| base_logic/gen_heap_bij.v | [BaseLogic.GenHeapBij](Simuliris/BaseLogic/GenHeapBij.lean) | gen_heap_bij_init |
| stacked_borrows/helpers.v | [StackedBorrows.Helpers](Simuliris/StackedBorrows/Helpers.lean) | repeat_lookup_lt_length |
| stacked_borrows/type.v | [StackedBorrows.Type](Simuliris/StackedBorrows/Type.lean) | sub_ref_types_sum_further |
| stacked_borrows/locations.v | [StackedBorrows.Locations](Simuliris/StackedBorrows/Locations.lean) | shift_loc_block |
| stacked_borrows/lang_base.v | [StackedBorrows.LangBase](Simuliris/StackedBorrows/LangBase.lean) | event |
| stacked_borrows/notation.v | [StackedBorrows.Notation](Simuliris/StackedBorrows/Notation.lean) | solve_closed |
| stacked_borrows/expr_semantics.v | [StackedBorrows.ExprSemantics](Simuliris/StackedBorrows/ExprSemantics.lean) | mem_expr_step |
| stacked_borrows/bor_semantics.v | [StackedBorrows.BorSemantics](Simuliris/StackedBorrows/BorSemantics.lean) | bor_step |
| stacked_borrows/parallel_subst.v | [StackedBorrows.ParallelSubst](Simuliris/StackedBorrows/ParallelSubst.lean) | free_vars_subst_map |
| stacked_borrows/lang.v | [StackedBorrows.Lang](Simuliris/StackedBorrows/Lang.lean) | bor_lang |
| stacked_borrows/tactics.v | [StackedBorrows.Tactics](Simuliris/StackedBorrows/Tactics.lean) | base_step |
| stacked_borrows/defs.v | [StackedBorrows.Defs](Simuliris/StackedBorrows/Defs.lean) | state_upd_calls |
| stacked_borrows/steps_foreach.v | [StackedBorrows.StepsForeach](Simuliris/StackedBorrows/StepsForeach.lean) | for_each_dom |
| stacked_borrows/steps_list.v | [StackedBorrows.StepsList](Simuliris/StackedBorrows/StepsList.lean) | stack_item_tagged_NoDup_eq |
| stacked_borrows/steps_access.v | [StackedBorrows.StepsAccess](Simuliris/StackedBorrows/StepsAccess.lean) | dealloc1_singleton_Some |
| stacked_borrows/steps_wf.v | [StackedBorrows.StepsWf](Simuliris/StackedBorrows/StepsWf.lean) | base_step_wf |
| stacked_borrows/steps_progress.v | [StackedBorrows.StepsProgress](Simuliris/StackedBorrows/StepsProgress.lean) | retag_base_step |
| stacked_borrows/steps_retag.v | [StackedBorrows.StepsRetag](Simuliris/StackedBorrows/StepsRetag.lean) | retag_fn_entry_item_active |
| stacked_borrows/steps_inv.v | [StackedBorrows.StepsInv](Simuliris/StackedBorrows/StepsInv.lean) | head_alloc_inv |
| stacked_borrows/class_instances.v | [StackedBorrows.ClassInstances](Simuliris/StackedBorrows/ClassInstances.lean) | safe_implies_retag_weak_result |
| stacked_borrows/tkmap_view.v | [StackedBorrows.TkmapView](Simuliris/StackedBorrows/TkmapView.lean) | tkmap_insert_big |
| stacked_borrows/logical_state.v | [StackedBorrows.LogicalState](Simuliris/StackedBorrows/LogicalState.lean) | sbor_init |
| stacked_borrows/inv_accessors.v | [StackedBorrows.InvAccessors](Simuliris/StackedBorrows/InvAccessors.lean) | bor_state_own_access1_write |
| stacked_borrows/steps_refl.v | [StackedBorrows.StepsRefl](Simuliris/StackedBorrows/StepsRefl.lean) | sim_fork |
| stacked_borrows/steps_opt.v | [StackedBorrows.StepsOpt](Simuliris/StackedBorrows/StepsOpt.lean) | source_red_call |
| stacked_borrows/primitive_laws.v | [StackedBorrows.PrimitiveLaws](Simuliris/StackedBorrows/PrimitiveLaws.lean) | exports |
| stacked_borrows/proofmode.v | [StackedBorrows.Proofmode](Simuliris/StackedBorrows/Proofmode.lean) | log_rel |
| stacked_borrows/wf.v | [StackedBorrows.Wf](Simuliris/StackedBorrows/Wf.lean) | expr_gen_ctx_wf_fill |
| stacked_borrows/log_rel_structural.v | [StackedBorrows.LogRelStructural](Simuliris/StackedBorrows/LogRelStructural.lean) | sim_refl |
| stacked_borrows/behavior.v | [StackedBorrows.Behavior](Simuliris/StackedBorrows/Behavior.lean) | ctx_ref |
| stacked_borrows/refl.v | [StackedBorrows.Refl](Simuliris/StackedBorrows/Refl.lean) | log_rel_closed_1 |
| stacked_borrows/adequacy.v | [StackedBorrows.Adequacy](Simuliris/StackedBorrows/Adequacy.lean) | log_rel_adequacy |
| stacked_borrows/examples/lib.v | [StackedBorrows.Examples.Lib](Simuliris/StackedBorrows/Examples/Lib.lean) | new_place_safe_reach |
| stacked_borrows/examples/pure.v | [StackedBorrows.Examples.Pure](Simuliris/StackedBorrows/Examples/Pure.lean) | test1 |
| stacked_borrows/examples/opt1.v | [StackedBorrows.Examples.Opt1](Simuliris/StackedBorrows/Examples/Opt1.lean) | sim_opt1'_ctx |
| stacked_borrows/examples/opt1_down.v | [StackedBorrows.Examples.Opt1Down](Simuliris/StackedBorrows/Examples/Opt1Down.lean) | sim_opt1_down_ctx |
| stacked_borrows/examples/opt2.v | [StackedBorrows.Examples.Opt2](Simuliris/StackedBorrows/Examples/Opt2.lean) | sim_opt2'_ctx |
| stacked_borrows/examples/opt2_down.v | [StackedBorrows.Examples.Opt2Down](Simuliris/StackedBorrows/Examples/Opt2Down.lean) | sim_opt2_down_ctx |
| stacked_borrows/examples/opt3.v | [StackedBorrows.Examples.Opt3](Simuliris/StackedBorrows/Examples/Opt3.lean) | sim_opt3_ctx |
| stacked_borrows/examples/opt3_down.v | [StackedBorrows.Examples.Opt3Down](Simuliris/StackedBorrows/Examples/Opt3Down.lean) | sim_opt3_down_ctx |
| stacked_borrows/examples/coinductive.v | [StackedBorrows.Examples.Coinductive](Simuliris/StackedBorrows/Examples/Coinductive.lean) | sim_loop_ctx |
| tree_borrows/locations.v | [TreeBorrows.Locations](Simuliris/TreeBorrows/Locations.lean) | shift_loc_block |
| tree_borrows/tree.v | [TreeBorrows.Tree](Simuliris/TreeBorrows/Tree.lean) | exists_immediate_child_dec |
| tree_borrows/lang_base.v | [TreeBorrows.LangBase](Simuliris/TreeBorrows/LangBase.lean) | event |
| tree_borrows/notation.v | [TreeBorrows.Notation](Simuliris/TreeBorrows/Notation.lean) | solve_closed |
| tree_borrows/expr_semantics.v | [TreeBorrows.ExprSemantics](Simuliris/TreeBorrows/ExprSemantics.lean) | mem_expr_step |
| tree_borrows/tree_lemmas.v | [TreeBorrows.TreeLemmas](Simuliris/TreeBorrows/TreeLemmas.lean) | fold_immediate_children_at_count |
| tree_borrows/bor_semantics.v | [TreeBorrows.BorSemantics](Simuliris/TreeBorrows/BorSemantics.lean) | with_three_children and relation checks |
| tree_borrows/bor_lemmas.v | [TreeBorrows.BorLemmas](Simuliris/TreeBorrows/BorLemmas.lean) | create_child_same_rel_dec |
| tree_borrows/parallel_subst.v | [TreeBorrows.ParallelSubst](Simuliris/TreeBorrows/ParallelSubst.lean) | free_vars_subst_map |
| tree_borrows/lang.v | [TreeBorrows.Lang](Simuliris/TreeBorrows/Lang.lean) | bor_lang |
| tree_borrows/tactics.v | [TreeBorrows.Tactics](Simuliris/TreeBorrows/Tactics.lean) | base_step |
| tree_borrows/defs.v | [TreeBorrows.Defs](Simuliris/TreeBorrows/Defs.lean) | state_upd_calls |
| tree_borrows/steps_foreach.v | [TreeBorrows.StepsForeach](Simuliris/TreeBorrows/StepsForeach.lean) | init_mem_lookup_fresh_inv |
| tree_borrows/steps_preserve.v | [TreeBorrows.StepsPreserve](Simuliris/TreeBorrows/StepsPreserve.lean) | memory_access_protected_initialized_preserves_nondis |
| tree_borrows/steps_wf.v | [TreeBorrows.StepsWf](Simuliris/TreeBorrows/StepsWf.lean) | zero_sized_memory_access_unchanged |
| tree_borrows/steps_progress.v | [TreeBorrows.StepsProgress](Simuliris/TreeBorrows/StepsProgress.lean) | end_call_base_step |
| tree_borrows/steps_inv.v | [TreeBorrows.StepsInv](Simuliris/TreeBorrows/StepsInv.lean) | head_alloc_inv |
| tree_borrows/class_instances.v | [TreeBorrows.ClassInstances](Simuliris/TreeBorrows/ClassInstances.lean) | safe_implies_retag_result_weak |
| tree_borrows/tkmap_view.v | [TreeBorrows.TkmapView](Simuliris/TreeBorrows/TkmapView.lean) | tkmap_insert_big |
| tree_borrows/trees_equal/disabled_in_practice.v | [TreeBorrows.TreesEqual.DisabledInPractice](Simuliris/TreeBorrows/TreesEqual/DisabledInPractice.lean) | active_child |
| tree_borrows/trees_equal/trees_equal_base.v | [TreeBorrows.TreesEqual.TreesEqualBase](Simuliris/TreeBorrows/TreesEqual/TreesEqualBase.lean) | tree_equal_asymmetric_write_pre_protected |
| tree_borrows/logical_state.v | [TreeBorrows.LogicalState](Simuliris/TreeBorrows/LogicalState.lean) | sbor_init |
| tree_borrows/trees_equal/random_lemmas.v | [TreeBorrows.TreesEqual.RandomLemmas](Simuliris/TreeBorrows/TreesEqual/RandomLemmas.lean) | parents_not_disabled_child_not_active |
| tree_borrows/inv_accessors.v | [TreeBorrows.InvAccessors](Simuliris/TreeBorrows/InvAccessors.lean) | loc_controlled_dealloc_update |
| tree_borrows/tree_access_laws.v | [TreeBorrows.TreeAccessLaws](Simuliris/TreeBorrows/TreeAccessLaws.lean) | local_access_preserves_unchanged |
| tree_borrows/tag_protected_laws.v | [TreeBorrows.TagProtectedLaws](Simuliris/TreeBorrows/TagProtectedLaws.lean) | call_set_interp_mono |
| tree_borrows/loc_controlled_laws.v | [TreeBorrows.LocControlledLaws](Simuliris/TreeBorrows/LocControlledLaws.lean) | bor_state_own_no_active_child |
| tree_borrows/wishlist.v | [TreeBorrows.Wishlist](Simuliris/TreeBorrows/Wishlist.lean) | reexports |
| tree_borrows/trees_equal/trees_equal_initcall.v | [TreeBorrows.TreesEqual.TreesEqualInitcall](Simuliris/TreeBorrows/TreesEqual/TreesEqualInitcall.lean) | trees_equal_mono |
| tree_borrows/step_laws/steps_refl.v | [TreeBorrows.StepLaws.StepsRefl](Simuliris/TreeBorrows/StepLaws/StepsRefl.lean) | sim_fork |
| tree_borrows/trees_equal/trees_equal_more_access.v | [TreeBorrows.TreesEqual.TreesEqualMoreAccess](Simuliris/TreeBorrows/TreesEqual/TreesEqualMoreAccess.lean) | trees_equal_allows_more_access |
| tree_borrows/trees_equal/trees_equal_preserved_by_access_base.v | [TreeBorrows.TreesEqual.TreesEqualPreservedByAccessBase](Simuliris/TreeBorrows/TreesEqual/TreesEqualPreservedByAccessBase.lean) | disabled_tag_tree_apply_access_irreversible |
| tree_borrows/trees_equal/trees_equal_transitivity.v | [TreeBorrows.TreesEqual.TreesEqualTransitivity](Simuliris/TreeBorrows/TreesEqual/TreesEqualTransitivity.lean) | trees_equal_trans |
| tree_borrows/trees_equal/trees_equal_preserved_by_access.v | [TreeBorrows.TreesEqual.TreesEqualPreservedByAccess](Simuliris/TreeBorrows/TreesEqual/TreesEqualPreservedByAccess.lean) | trees_equal_preserved_by_access |
| tree_borrows/trees_equal/trees_equal_dealloc.v | [TreeBorrows.TreesEqual.TreesEqualDealloc](Simuliris/TreeBorrows/TreesEqual/TreesEqualDealloc.lean) | tree_equal_allows_more_deallocation |
| tree_borrows/step_laws/steps_refl_delete.v | [TreeBorrows.StepLaws.StepsReflDelete](Simuliris/TreeBorrows/StepLaws/StepsReflDelete.lean) | sim_free_public |
| tree_borrows/trees_equal/trees_equal_endcall_law.v | [TreeBorrows.TreesEqual.TreesEqualEndcallLaw](Simuliris/TreeBorrows/TreesEqual/TreesEqualEndcallLaw.lean) | disabled_tag_remove_call |
| tree_borrows/trees_equal/trees_equal_endcall_law_2.v | [TreeBorrows.TreesEqual.TreesEqualEndcallLaw2](Simuliris/TreeBorrows/TreesEqual/TreesEqualEndcallLaw2.lean) | disabled_tag_access_all_protected_initialized |
| tree_borrows/step_laws/steps_refl_endcall.v | [TreeBorrows.StepLaws.StepsReflEndcall](Simuliris/TreeBorrows/StepLaws/StepsReflEndcall.lean) | sim_endcall |
| tree_borrows/early_proofmode.v | [TreeBorrows.EarlyProofmode](Simuliris/TreeBorrows/EarlyProofmode.lean) | log_rel |
| tree_borrows/step_laws/steps_read_write_simple.v | [TreeBorrows.StepLaws.StepsReadWriteSimple](Simuliris/TreeBorrows/StepLaws/StepsReadWriteSimple.lean) | sim_write_public |
| tree_borrows/trees_equal/trees_equal_create_child.v | [TreeBorrows.TreesEqual.TreesEqualCreateChild](Simuliris/TreeBorrows/TreesEqual/TreesEqualCreateChild.lean) | trees_equal_create_child |
| tree_borrows/step_laws/steps_retag.v | [TreeBorrows.StepLaws.StepsRetag](Simuliris/TreeBorrows/StepLaws/StepsRetag.lean) | sim_retag_public |
| tree_borrows/step_laws/steps_opt.v | [TreeBorrows.StepLaws.StepsOpt](Simuliris/TreeBorrows/StepLaws/StepsOpt.lean) | source_red_call |
| tree_borrows/step_laws/steps_local.v | [TreeBorrows.StepLaws.StepsLocal](Simuliris/TreeBorrows/StepLaws/StepsLocal.lean) | sim_free_local |
| tree_borrows/trees_equal/disabled_tag_rejects_read_precisely.v | [TreeBorrows.TreesEqual.DisabledTagRejectsReadPrecisely](Simuliris/TreeBorrows/TreesEqual/DisabledTagRejectsReadPrecisely.lean) | read_fails_disabled_tag_or_prot_act_child |
| tree_borrows/step_laws/steps_unique.v | [TreeBorrows.StepLaws.StepsUnique](Simuliris/TreeBorrows/StepLaws/StepsUnique.lean) | sim_write_activate_protected |
| tree_borrows/trees_equal/trees_equal_asymmetric_prot.v | [TreeBorrows.TreesEqual.TreesEqualAsymmetricProt](Simuliris/TreeBorrows/TreesEqual/TreesEqualAsymmetricProt.lean) | tree_equal_asymmetric_write_protected |
| tree_borrows/step_laws/steps_prot.v | [TreeBorrows.StepLaws.StepsProt](Simuliris/TreeBorrows/StepLaws/StepsProt.lean) | source_write_protected_active |
| tree_borrows/trees_equal/trees_equal_source_read.v | [TreeBorrows.TreesEqual.TreesEqualSourceRead](Simuliris/TreeBorrows/TreesEqual/TreesEqualSourceRead.lean) | tree_equal_asymmetric_read_source |
| tree_borrows/step_laws/steps_source_only.v | [TreeBorrows.StepLaws.StepsSourceOnly](Simuliris/TreeBorrows/StepLaws/StepsSourceOnly.lean) | source_copy_in_simulation |
| tree_borrows/steps_all.v | [TreeBorrows.StepsAll](Simuliris/TreeBorrows/StepsAll.lean) | reexports |
| tree_borrows/primitive_laws.v | [TreeBorrows.PrimitiveLaws](Simuliris/TreeBorrows/PrimitiveLaws.lean) | reexports |
| tree_borrows/proofmode.v | [TreeBorrows.Proofmode](Simuliris/TreeBorrows/Proofmode.lean) | reexports |
| tree_borrows/wf.v | [TreeBorrows.Wf](Simuliris/TreeBorrows/Wf.lean) | expr_gen_ctx_wf_fill |
| tree_borrows/log_rel_structural.v | [TreeBorrows.LogRelStructural](Simuliris/TreeBorrows/LogRelStructural.lean) | sim_refl |
| tree_borrows/behavior.v | [TreeBorrows.Behavior](Simuliris/TreeBorrows/Behavior.lean) | ctx_ref |
| tree_borrows/refl.v | [TreeBorrows.Refl](Simuliris/TreeBorrows/Refl.lean) | log_rel_closed_1 |
| tree_borrows/adequacy.v | [TreeBorrows.Adequacy](Simuliris/TreeBorrows/Adequacy.lean) | log_rel_adequacy |
| tree_borrows/examples/lib.v | [TreeBorrows.Examples.Lib](Simuliris/TreeBorrows/Examples/Lib.lean) | new_place_safe_reach |
| tree_borrows/examples/protected/mutable_reorder_read_down.v | [TreeBorrows.Examples.Protected.MutableReorderReadDown](Simuliris/TreeBorrows/Examples/Protected/MutableReorderReadDown.lean) | prot_mutable_reorder_read_down_ctx |
| tree_borrows/examples/protected/mutable_reorder_read_up.v | [TreeBorrows.Examples.Protected.MutableReorderReadUp](Simuliris/TreeBorrows/Examples/Protected/MutableReorderReadUp.lean) | prot_mutable_reorder_read_up_ctx |
| tree_borrows/examples/protected/shared_reorder_read_down_escaped.v | [TreeBorrows.Examples.Protected.SharedReorderReadDownEscaped](Simuliris/TreeBorrows/Examples/Protected/SharedReorderReadDownEscaped.lean) | prot_shared_reorder_read_down_escaped_ctx |
| tree_borrows/examples/protected/shared_reorder_read_up_escaped.v | [TreeBorrows.Examples.Protected.SharedReorderReadUpEscaped](Simuliris/TreeBorrows/Examples/Protected/SharedReorderReadUpEscaped.lean) | prot_shared_reorder_read_up_escaped_ctx |
| tree_borrows/examples/protected/shared_insert_read.v | [TreeBorrows.Examples.Protected.SharedInsertRead](Simuliris/TreeBorrows/Examples/Protected/SharedInsertRead.lean) | prot_shared_insert_read_ctx |
| tree_borrows/examples/protected/shared_insert_read_coinductive.v | [TreeBorrows.Examples.Protected.SharedInsertReadCoinductive](Simuliris/TreeBorrows/Examples/Protected/SharedInsertReadCoinductive.lean) | unprot_shared_insert_read_coinductive_ctx |
| tree_borrows/examples/protected/mutable_reorder_write_down_activated.v | [TreeBorrows.Examples.Protected.MutableReorderWriteDownActivated](Simuliris/TreeBorrows/Examples/Protected/MutableReorderWriteDownActivated.lean) | prot_mutable_reorder_write_down_activated_ctx |
| tree_borrows/examples/protected/mutable_reorder_write_up_activated.v | [TreeBorrows.Examples.Protected.MutableReorderWriteUpActivated](Simuliris/TreeBorrows/Examples/Protected/MutableReorderWriteUpActivated.lean) | prot_mutable_reorder_write_up_activated_ctx |
| tree_borrows/examples/protected/mutable_reorder_write_up_activated_paper.v | [TreeBorrows.Examples.Protected.MutableReorderWriteUpActivatedPaper](Simuliris/TreeBorrows/Examples/Protected/MutableReorderWriteUpActivatedPaper.lean) | prot_mutable_reorder_write_up_activated_paper_ctx |
| tree_borrows/examples/unprotected/mutable_delete_read.v | [TreeBorrows.Examples.Unprotected.MutableDeleteRead](Simuliris/TreeBorrows/Examples/Unprotected/MutableDeleteRead.lean) | unprot_mutable_delete_read_ctx |
| tree_borrows/examples/unprotected/shared_delete_read_escaped.v | [TreeBorrows.Examples.Unprotected.SharedDeleteReadEscaped](Simuliris/TreeBorrows/Examples/Unprotected/SharedDeleteReadEscaped.lean) | unprot_shared_delete_read_escaped_ctx |
| tree_borrows/examples/unprotected/shared_delete_read_escaped_coinductive.v | [TreeBorrows.Examples.Unprotected.SharedDeleteReadEscapedCoinductive](Simuliris/TreeBorrows/Examples/Unprotected/SharedDeleteReadEscapedCoinductive.lean) | unprot_shared_delete_read_escaped_coinductive_ctx |
| tree_borrows/examples/pure.v | [TreeBorrows.Examples.Pure](Simuliris/TreeBorrows/Examples/Pure.lean) | test1 |
| tree_borrows/read_read_reorder/low_level.v | [TreeBorrows.ReadReadReorder.LowLevel](Simuliris/TreeBorrows/ReadReadReorder/LowLevel.lean) | bor_steps_CopyEvt_commutes |
| tree_borrows/read_read_reorder/equivalence_def.v | [TreeBorrows.ReadReadReorder.EquivalenceDef](Simuliris/TreeBorrows/ReadReadReorder/EquivalenceDef.lean) | eventually_equal |
| tree_borrows/read_read_reorder/read_reorder.v | [TreeBorrows.ReadReadReorder.ReadReorder](Simuliris/TreeBorrows/ReadReadReorder/ReadReorder.lean) | read_reorder |

All 171 files in `_RocqProject` have counterparts. A recursive count of
`theories/` at the pin finds 172 Rocq files. The extra
`tree_borrows/helpers.v` lies outside the inventory and no active
module imports it. The listed `stacked_borrows/helpers.v` is included.
The sections below record the coverage, evidence and differences for
each group.

## Reading Rocq names

Iris-Lean creates a deprecated declaration under `Rocq.simuliris` for
each `rocq_alias` mapping. For example, searching for
`simuliris.simulang.class_instances.safe_implies_ge` finds the rule for
strict less-than. In proofs use `Simuliris.SimuLang.safe_implies_lt`.
Renamed Lean declarations have no forwarding aliases.

An ordinary Lean `module` client can import `Simuliris` for the entire
library or import the defining file. All internal `Require Export`
dependencies have public Lean imports. A plain Rocq `Require Import`
also loads names that a client can qualify without importing them
directly. A private Lean import hides those names downstream
(exception 2). For example, after importing
`stacked_borrows/steps_inv.v`, `Check @steps_progress.alloc_base_step.`
succeeds in Rocq. In Lean add
`import Simuliris.StackedBorrows.StepsProgress` to use
`Simuliris.StackedBorrows.alloc_base_step`. Making all imports public
would also propagate syntax and instance registrations. The report
compares distinct dependencies. Some files group public imports
first or combine repeated imports.

Rocq `Local Definition` and `Local Lemma` keep qualified names after
import. Lean uses an extra namespace or `protected` (exception 2).
For instance, a client can unfold `Slsls.bindCoindPred`,
`ClosedSim.bindCoindPred` and `TreeBorrows.BorSemantics.initialTree`,
and apply `StackedBorrows.sim_case`. A section `Let` disappears
when its section closes. At `simulang/gen_val_rel.v:141` this is
local notation in Lean. `Local Instance` controls registration.
For example, a Rocq client importing `simulation/slsls.v` can name
`expr_rel_func_ne` directly. The instance registration stays local, as
for `exprRelFunc_ne` in Lean. The final two global hints in that file
make `sim_stutter` and `sim_expr_stutter` available to search.

A `rocq_alias` on a record's `mk` names its Rocq constructor, including
the default `Build_…` names. Projection aliases follow the fields in record
order. Some Rocq names denote syntax. Lean abbreviations with declarations
carry aliases too. For syntax that expands directly, use this index
(exception 2). Local notation ends with the section that introduced it.

| Source | Rocq spelling | Where to look in Lean |
| --- | --- | --- |
| simulation/language.v:27,90 | `mixin_prog` | Local `mixin_prog F` in each scope. The first use supplies the mixin's `Func` binder. |
| simulation/closed_sim.v:21 | `expr_rel` | The imported `ExprRel` from `Simulation.Slsls` has the same expansion. |
| simulang/logical_heap.v:195 | `block_size` | Local `block_size` fixes the heap names. |
| simulang/notation.v:13–16,110–113 | `Seq`, `SeqEctx`, `Alloc`, `Free`, `NONE`, `NONEV`, `SOME`, `SOMEV` | The first four take parenthesized operands. Use `sl` for option expressions and `sv` for option values. |
| simulang/gen_refl.v:17–18, pure_refl.v:13–14, globalbij.v:15–16, log_rel_structural.v:10–11, heapbij.v:40 | `val_rel`, `log_rel` | Local `vrel` and `lrel`. Heapbij needs only `vrel`. |
| simulang/simple_inv/inv.v:17–18 and na_inv/inv.v:67–68 | `val_rel`, `log_rel` | Open the corresponding namespace for the scoped notations `val_rel` and `log_rel`. |
| stacked_borrows/notation.v:45,96 and tree_borrows/notation.v:79 | `int`, `Skip` | `sbt(int)`, `sb(Skip)` and `tb(Skip)`. |
| stacked_borrows/logical_state.v:111 and tree_borrows/logical_state.v:182 | `state_rel` | The local notation supplies the scalar relation parameter `R` in `BijectionLemmas`. Its earlier definition carries the alias. |
| stacked_borrows/inv_accessors.v:16 and tree_borrows/inv_accessors.v:17–18 | `bor_interp`, `bor_interp_inner` | Local notation supplies `scRel`. Only Tree Borrows has the inner interpretation. |
| tree_borrows/bor_semantics.v:1011 | `unwrap` | Local `unwrap` supplies the equality proof to `unpackOption`. |

Two declarations end in `Abort` at the pin. Neither
`simulang/na_inv/examples/derived.v:251–254`'s `target_store_sc` nor
`stacked_borrows/tkmap_view.v:445–450`'s `tkmap_view_make_public`
exports a theorem. The sixteen `Succeed Example foo` checks in
`tree_borrows/bor_semantics.v:1033–1048` likewise leave no constant.
The corresponding anonymous Lean examples check the same equalities.

### Reduction

A Rocq proof ending in `Qed` can return data. Its opacity matters to
conversion even for an instance. In Lean such instances use `opaque`
with the `instance` attribute and a checked body. For example,
`simulang/locations.v:13–29` gives equality and countability for blocks
and locations. The port supplies the same operations and laws without
allowing a client to unfold the instances by reflexivity. In
`simulang/na_inv/na_locs.v:519–524,544–548,604–607` the three filter
steps consequently use equality of constructors, just as the source
uses `filter_cons_True` and `filter_cons_False`. In the tests,
`ElemG.transp` identifies the functors selected by
`subG_heapSig` and `subG_sheapSig` (`simulang/logical_heap.v:26`,
`simulang/primitive_laws.v:32`). Separate `#guard` checks evaluate
the concrete slot numbers. Such checks never supply a proof.

Equality decisions and countability remain separate instances
(exception 2). The class in stdpp/countable.v:11–15 takes an
`EqDecision` dictionary. Iris-Lean's `Pos.Countable` in
Iris/Std/Positives.lean:407–410 requires only the encoding, decoding
and inverse law. Thus countability need not invoke the separately
ported equality decisions for `LockState` (simulang/lang.v:217,232),
`Result` (stacked_borrows/lang.v:265,269 and tree_borrows/lang.v:273,277),
`EncExprLeaf` (tree_borrows/lang.v:182–211) or `AccessKind`
(tree_borrows/lang_base.v:230–243). In particular,
`Std/FiniteMapFold.lean` uses countability of the map values without
asking for their equality decision at tree_borrows/bor_semantics.v:854–866.
The language tests check by reflexivity that inference selects each
of the five named decisions.

In the other direction, Lean treats proofs of the same proposition
as definitionally equal (exception 2). Proof fields have theorem
projections. The following transparent source bodies also give
theorems or proof instances in Lean.

* The unsealing equalities at `base_logic/gen_sim_heap.v:61,67,74`,
  `base_logic/gen_sim_prog.v:46`, `simulang/logical_heap.v:54,67,77,83`
  and the two `tkmap_view.v` files (Stacked 590,596 and Tree 598,604)
  retain their equality statements. Each still projects the seal's proof.
* For the view records in the same files (Stacked 148, Tree 162),
  the predicate stays transparent as `tkmapViewRelRaw`. The
  `tkmapViewRel` instance contains just the `IsViewRel` proof.
* `stacked_borrows/helpers.v:108` supplies the partial order law,
  `stacked_borrows/type.v:159` eliminates into `Prop` and
  `tree_borrows/bor_semantics.v:413` proves the protector equivalence.
  The decision transformer `decisionEquiv` at line 427 still computes
  on the witness decision without inspecting the equivalence proof.

## logic/satisfiable.v

* Lines 5–18 define the four fields of `Satisfiable`. The class needs
  `BI` and `BIUpdate`. The derived rules and framed instance retain
  `BIAffine` as in the checked Rocq types. `satFrame` itself needs only
  the BI and external predicate.
* Lines 20–73 use monotonicity, including both directions in `sat_equiv`.
  `sat_or` uses the Boolean existential as in `or_alt`. The implication
  and wand proofs use the two distinct elimination rules.
* Lines 75–102 give the framed predicate and instance. The latter moves
  the frame under update and existential before using the original
  instance. Compare `simulation/adequacy.v:47–53,331–343` with
  `SimulirisTest/Satisfiable.lean`. These tests exercise the same order
  of elimination and instance selection without assuming a simulation.
* Lines 106–133 instantiate the class with a zero-index witness.
  Update elimination uses the unit frame, introduction uses validity of
  the unit and the last lemma uses vacuity of later at zero.

### Encoding differences

Rocq's implicit step index in this file is already natural. In a Rocq
session importing `simuliris.logic.satisfiable`, use `Set Printing All.`
then `Check @Satisfiable.` and `Check @isat.` to expose
`stepindex_finite.natSI`. No step-index cases are lost here.

* **Lean idiom (2), lines 17, 27–33.** Lean class fields cannot quantify
  over universe levels. `Satisfiable.sat_exists` quantifies at the carrier
  universe. The public `sat_exists` theorem derives elimination at any
  universe by factoring through the image in the carrier, using the same
  witness in both directions. Lean has no Rocq setoid rewriting obligation
  to register. `sat_if` and `sat_equiv` give the two properness laws as
  theorems. Iris-Lean's `BI.equiv_iff` identifies equality with mutual
  entailment, used explicitly by `sat_equiv`.
* **Lean idiom (2), lines 108–121.** `UPred.holds` accepts `ValidAt M 0`,
  so `isat` packs the resource with its validity proof. `isat_iff` proves
  equivalence to the unpacked witness statement. `validN_op_left` discards
  the unit frame from the updated validity witness. The resource binder
  uses Iris-Lean's `UORA`, the interface of its `UPred` and `IResUR`.
  `UCMRA` extends it in `Iris/Algebra/CMRA.lean`, so the instance also
  specializes to the source's classical unital algebras.

## simulation/language.v

* Lines 4–243 separate the classification type, 14 mixin laws, bundled
  language and projections. The five carriers have independent universe
  parameters. The call rule is an equivalence. The value rule is the
  forward exclusion only. The primed forms of context laws still refer
  to classification before the corresponding value lemmas.
* Lines 244–498 keep `PrimStep` relational with two explicit fill
  equations. `base_redex_unique` factors the contexts by `step_by_val`,
  uses injectivity and excludes a value by `val_base_stuck`. The result
  retains composition with the empty context. No unit law for context
  composition is required. Compare `simulation/lifting.v:26–35` with the
  decomposition using `fill_reducible_prim_step` in the language tests.
  For list contexts, `subRedexes_of_fillItem` reduces the proof of
  `SubRedexesAreValues` to immediate holes. SimuLang and both borrow
  models describe the operands evaluated before the head step with
  `StrictOperands`. Each language proves that every `fillItem` hole is
  such an operand. The same fact handles base steps and safety proofs.
* Lines 500–835 keep the pool split into prefix, scheduled thread and
  suffix. Children go last. `pool_step_iff` proves the indexed update
  characterization in both directions. The context lifting proof
  distinguishes scheduling the selected occurrence from a different one.
  Sub-pool steps may change the scheduled index.
* Lines 836–1030 lift no-fork prefixes to singleton and general pools.
  An empty prefix only gives trace inclusion. A following primitive
  step gives equality with the singleton trace set. The entry lookup
  test mirrors `simulation/adequacy.v:329` via `safe_call_in_prg`,
  `pool_safe_call_in_prg`, `fill_not_stuck` and `prim_step_call_inv`.
* Lines 1033–1143 retain safety as a premise of `SafeReach`, context
  closure of the postcondition and the two pool rules. Both discrete
  OFEs work at an arbitrary Iris-Lean step-index type.

### Encoding differences

All of these are Lean idioms (2).

* Lines 10–147 use `Ident` (a list of bytes) for arbitrary Rocq strings.
  `Ident.ofString` encodes text as UTF-8. Bytes outside UTF-8 remain
  representable. `GMap` and `GSet` in `Std/FiniteMap.lean` use Lean's
  extensional finite trees and Iris-Lean's lawful map and set instances.
  `GMap.ext`, `mem_dom` and `lookup_union` give extensionality, domain
  membership and the left-biased overlap rule. The distinct `∪ₘ`
  notation selects Iris map union explicitly.
* Lines 89–147, 199 and 322 use dependent record projections with Lean
  dot notation, structure literals for construction and
  `Function.Injective` theorems for `Inj (=) (=)`. The expression and
  value types select the notation through their language. `Option.isSome`
  is equivalent to the existential lookup by `Option.isSome_iff_exists`.
  Lean's `List.set` preserves length even outside the domain.
* Lines 787–859 use Batteries `List.Subperm` for stdpp `⊆+`.
  `Stdpp.submseteq_iff_subperm` in `Std/Subperm.lean` proves equivalence
  with the five stdpp rules. `List.Subperm.set` moves two matching
  occurrences to the front and cancels them as in `submseteq_insert`.
* Lines 1136–1143 give `exprO` and `threadIdO` as discrete OFE structures
  with instances on the original carriers. Iris-Lean uses equality for
  OFE equivalence. The instance on the natural-number abbreviation
  `ThreadId` is scoped to `Simuliris` to avoid changing unrelated clients.
  Tests check both distance relations definitionally and apply
  `@exprEquiv` to the index structure before the language.

## simulation/fairness.v

* Lines 16–193 keep executions as functions into left-associated triples,
  with `DivExec` bundling the initial-state and step proofs. Advancement,
  extension and trace extraction use the same indices. Active threads are
  defined by filtering indexed expressions. Both the simulation and
  playground proofs use `Stdpp.mem_filter_indices` to recover the
  expression at each selected index. The proof from activity to
  enabledness requires pool safety.
* Lines 201–298 use well-founded induction on strict subsets of the
  initially active threads. The bound combines the chosen thread and
  remaining set by one plus their maximum. Coinduction uses the pair of
  fair divergence and safety as the invariant.
* Lines 305–472 distinguish single steps, finite traces, infinite steps
  and infinite nonempty traces with delays. `StepDecr` applies to every
  other entry in the original map. The proof of service for all active
  threads nests induction on a chosen delay inside strict subset induction.
* Lines 475–634 reconstruct delays backwards, resetting the scheduled
  entry to zero after incrementing the rest. Trace independence holds
  after filtering to active threads. `fair_div_coind_unfold` uses it to
  match the next round's chosen delays.
* Lines 639–776 construct an execution from the chosen successor.
  Induction on the initial delay bounds the wait. Advancing the execution
  to the point of continuous enabledness then gives fairness. The
  traditional-to-coinductive direction assumes safety. The converse and
  the coinductive-to-delay equivalence do not. Compare the conversions
  at `simulation/adequacy.v:223–227` with `SimulirisTest/Fairness.lean`.

### Encoding differences

* **Lean idiom (2), lines 19–75, 690–697.** Tuple projections on the
  abbreviation `ExecEntry` implement the pool, state and id notation.
  `CoeFun` projects the execution. Rocq program obligations are the
  `exec_diverges` fields of the corresponding structure literals.
* **Lean idiom (2), lines 201–206, 330–342.** Lean's `coinductive`
  predicates generate a `coinduct` rule. The invariant carries the
  arguments generalized by each Rocq `cofix`. Each recursive invocation
  supplies the next witness of that invariant, preserving the nonempty
  round or single-step premise.
* **Lean idiom (2), lines 586–593, 646–697.** The strong trace and step
  inversion use `Classical.indefiniteDescription` to return subtypes
  with the original witnesses. As in the two `Qed` proofs, these
  witnesses are opaque. Clients use their projections. The execution
  and delay functions are `noncomputable`. Recursion on the requested
  time remains structural.
  Rocq's `Print Assumptions fair_div_traditional_coind.` reports classical
  logic and constructive indefinite description. Lean uses standard choice.

## simulation/behavior.v

* Lines 14–64 preserve target before source, the safe source premise,
  divergence, return and safety in order. The alternate judgment permits
  any target behavior when the source has undefined behavior.
* Lines 67–168 use induction on behaviors and pool steps. The classical
  cases in the equivalence proof are separate from `prog_ref_trans`.
* Lines 170–201 require initial related states to be equal. Reflexivity
  and transitivity each need only the corresponding observation law.
  The transitivity proof obtains intermediate safety from the second
  refinement before applying the first. It uses the matched intermediate
  return as input to the second return clause.
  `SimulirisTest/Behavior.lean` tests the shared initializer pattern used
  by `simulang/behavior.v:14–15,52–56` and the directions of safety and
  divergence.

**Lean idiom (2), lines 170–201.** The relation laws are given as their
universally quantified propositions. This keeps transitivity in `Prop`
while Lean's general `Trans` class is data in `Type`. The quantified
program and value arguments are available directly to clients.

## simulang/base.v and simulang/locations.v

* Both paired-list lemmas in `base.v:6–25` induct on the first list
  with the other list and predicate generalized. Witness collection
  inverts the empty and cons cases, extracts the head and tail witnesses
  separately and constructs their cons. Right projection retains the
  length premise. Compare `heapbij.v:215–216` with the witness and
  projection test in `SimulirisTest/SimuLang/Locations.lean`.
* `locations.v:6–71` keeps the dynamic/global block sum, signed index,
  countability through sums and products, both infinite instances,
  constructor tests, injections and offset laws. The tests exercise
  freshness and offsets together, used at `lang.v:704–724,1040–1050`.

### Encoding differences

* **Iris-Lean feature (4), base.v:6–25.** Both lemmas quantify over
  `SI : sidx` upstream. `Iris/BI/BI.lean` at dd3afcc7 fixes the BI
  to natural step indices. These two lemmas cannot instantiate another
  index type. Their list element types and BI carrier remain independent.
* **Lean idiom (2), locations.v:6–38.** `Pos.xH` is binary positive one.
  `Std/Countable.lean` supplies the missing countability instances
  for sums, products and bytes, with explicit decoding inverses.
  Extensional maps order keys by positive codes. `Pos.Countable.lawfulEqOrd`
  uses injectivity to show that this comparison recognizes exactly equal
  keys. The [heap metadata](#base_logicgen_sim_heapv) rules also
  expose the codes themselves.
* **Lean idiom (2), locations.v:31–38.** Iris-Lean's `InfiniteType`
  supplies an injective enumeration. `Std/Infinite.lean` extends it with
  stdpp's permutation-invariant fresh function, including the original
  partial inverse construction, maximum fold for positives and product
  embedding. `posBound_toNat` gives the maximum update law. `is_fresh`
  proves the finite set version used by allocation.
  For `loc_infinite`, `Print` shows that all three languages use
  `prod_infinite_r` from stdpp/infinite.v:136–137 (also
  stacked_borrows/locations.v:24–26 and tree_borrows/locations.v:28–30).
  The corresponding Lean instances select `prodInfiniteR` explicitly.
  They use the default block and a fresh integer offset, folding
  `max (i + 1)` from zero over **all** offsets. This differs from
  choosing a fresh block for allocation. The location tests check
  both a single offset and offsets from distinct blocks by reduction.
  In both borrow models `Loc` abbreviates a product. Outside the
  corresponding namespace use `open scoped Simuliris.StackedBorrows`
  or `open scoped Simuliris.TreeBorrows` to select `locInfinite`.
  Otherwise the generic product instance chooses a fresh block.
* **Lean idiom (2), locations.v:70–71.** For an arbitrary integer `i`,
  Rocq closes `Loc b 0 +ₗ i = Loc b i` by reflexivity. Lean cannot
  reduce `0 + i` until it knows the constructor of `i`. The corresponding
  `mk_locAdd` uses integer addition's left identity. It also supplies
  the conversion in `heapbij.v` (`alloc_rel_free`, `heapbij_insertN`)
  and `logical_heap.v` (`heap_block_size_rel_init_mem`,
  `heap_block_size_inj`, `heap_block_size_lookup`, `heap_free`).

## simulang/lang.v and simulang/wf.v

* `lang.v:37–320` keeps the syntax, classifications, unboxed test, heap,
  initializer and instances inside `SimpLang`. The four discrete OFEs
  use natural indices already in Rocq (`Set Printing All. Check @stateO.`
  and similarly for `locO`, `valO` and `exprO`). The anonymous inhabited
  lock instance is the zero-reader state.
* Lines 323–590 distinguish 21 evaluation items from 29 general items.
  Right-to-left evaluation requires a value on the right before taking
  a left step. A while loop unrolls before the condition is evaluated.
  The head decompositions retain the order of every remaining child.
* Lines 592–828 preserve single substitution and the interpreter for
  primitive operations. Equality requires at least one unboxed operand.
  Quotient and remainder use truncation and reject zero divisors. Signed
  bit operations use `Iris.Std.BitOp`. For mixed-sign AND and OR, Lean's
  `decide` can stop at `FromMathlib.Nat.ldiff`. Its `testBit_ldiff` lemma
  and `Nat.eq_of_testBit_eq` give `ldiff a b = a ^^^ (a &&& b)`, which
  reduces on numerals. The array proof inducts over cells, with singleton
  union on the left. Four interval lemmas precede the lookup
  characterization for freeing memory.
* Lines 830–1069 keep 24 base steps. `FreeN` requires the exact extent of
  a dynamic block even though the auxiliary `freeMem` operates on any
  range. Non-atomic accesses use both phases and retain the original
  reader counts or write lock. The proof of `fill_eq` removes the last
  item from both decompositions using non-value injectivity.
* Lines 1072–1307 preserve both orders of interaction with parallel
  substitution. Composition and the free variable result induct over
  fresh insertions. The mixin uses the preceding classification, filling
  and substitution lemmas. `simpLang` packages it as a `Language`.
* `wf.v:7–101` lifts an arbitrary head condition, including its own
  value case. Both filling proofs induct over the context, then split
  by item. Compare the outer item and sibling obligations at
  `log_rel_structural.v:43–77` with `SimulirisTest/SimuLang/Wf.lean`.
  That test also changes one of two identical subexpressions under
  a fork and uses the generic call rule on the packaged language.

### Encoding differences

* **Lean idiom (2), lang.v:25–28,93–96,624–626,842–844,1304–1307.**
  Open `Simuliris.SimuLang.SimpLang` for the concrete names and scoped
  sequence notation. `ofVal` abbreviates the constructor. Namespaces
  disambiguate the concrete and generic interfaces. The full expression
  and value parsers belong to `notation.v`.
* **Lean idiom (2), lang.v:217–315.** Decidable equality is derived.
  `Val.encodeTree` and `Val.decodeTree` expose the two recursive functions
  local to the countability proof in Rocq. The inverse is proved by
  induction with the same tags and default value. `Std/GenTree.lean`
  encodes a tree by a list of leaves and arity/tag pairs. Its mutual
  recursion is related to list flattening by `childrenToList_eq_flatMap`.
* **Lean idiom (2), lang.v:696–828,1072–1257.** The map operations are
  extensional. `GMap.partialMap_insert` proves equality of Iris's
  alter-based insertion and Lean's library insertion, allowing
  `GMap.inductionOn` to reuse Iris's finite-map induction. Binder deletion
  and insertion are in `Std/Binders.lean`. The qualified
  `freeVars.binderToCtx` is needed in the public definition of free
  variables. `SimpLang.binderDelete_eq` requires qualification.
* **Lean idiom (2), wf.v:52–101.** List `Forall` is expressed by
  universal quantification over members. The cons, append and singleton
  laws are Lean's `List.forall_mem_*` equivalences. The same head and
  sibling premises are recovered on each item.

## simulation/simulation.v

* Lines 9–29 expose two classes with the postcondition first, then the
  thread id, target and source. `Sim` uses a value postcondition and
  `SimE` uses an expression postcondition. The two notations reduce
  definitionally to the corresponding methods as checked in
  `SimulirisTest/Simulation.lean`. Compare the two instance bodies at
  `slsls.v:265–275`.
* **Lean idiom (2), lines 9–29.** Rocq's single-method classes are
  convertible to functions. Lean class projections `sim` and `simExpr`
  apply their fields. The same field projection implements the single
  methods of `PureExec` and `SafeImplies` (lifting.v:21,69) and
  `Closed` in the two borrow languages (lang_base.v:210,355
  respectively). The scoped syntax uses Iris-Lean's postcondition
  delimiters, with compound right operands parenthesized as in `WP`.
  The commented-out binder syntax is absent upstream.
* **Iris-Lean feature (4), lines 9–15.** Both classes take a BI at
  arbitrary `SI` upstream. As with the paired-list lemmas the BI here
  fixes natural indices. The language remains independently polymorphic.

## simulation/slsls.v

* Lines 13–90 put program tables in the state interpretation and name
  them using `progsAre`. The pure-step law requires the same source
  step from every state. `simExprInner` takes the greatest and least
  recursions in that order. Its first update encloses all three cases.
  The second encloses both step alternatives, with a universal target
  step and the empty fork list required for stuttering. The matched
  alternative uses a no-fork source prefix, one source step, an updated
  and extended pool, the main continuation and the paired list starting
  at the **old** pool length. A call can stop under additional source
  context. Arguments and all possible returns use `extRel` at the
  original thread id.
* Lines 92–261 prove the two monotonicity lemmas separately. The
  least fixpoint recurs on target stuttering. The greatest takes that
  least fixpoint as its body. Both use the left-nested product in
  `SimArg`. `Std/Curry.lean` proves the round trips and distance laws.
  `greatestDef_fixpoint` unfolds both levels and uses congruence.
* Lines 265–482 expose the sealed expression instance and derive
  value simulation through `liftPost`. Strong coinduction uses
  disjunction. Strong least induction uses conjunction. The ordinary
  forms, strong monotonicity, update monotonicity and base cases
  follow in that order.
* Lines 485–606 retain both local bind predicates. `simExpr_bind` uses
  strong coinduction, generalizes the continuation, and uses
  `leastDef_ind`. After a source prefix the continuation may stutter.
  `no_forks_inv_r` separates a reflexive prefix from a final real step.
  The proof also transports the paired fork list and composes both call
  contexts. `simExpr_decompose` specializes bind to empty contexts.
* Lines 607–676 define `joinExpr` and `lockStep` and prove
  `simExpr_paco` by strong coinduction and least induction. Its client
  `lifting.v:386–413` needs the postcondition before the thread id,
  and uses the disjunction to resume the invariant or discharge the
  postcondition.
* Lines 677–869 lift the expression rules to values and derive inlining,
  framing, wands, state interpretation updates and stepping. The inline
  proof identifies the tables, inverts the target call and applies the
  pure-step law to the source. The source-step rule quantifies source
  first. The target-step rule groups both programs before both states.
* Lines 870–1190 use **separate** least fixpoints. Source elimination
  composes prefixes under pool safety. Source stuckness contradicts
  safety. Target reduction feeds the stuttering branch. The target
  bind proof inverts an arbitrary step of a filled reducible expression.
  Both bind proofs open the seal and apply the underlying fixpoint's
  unfolding law again in the continuation case.
  `SimulirisTest/Slsls.lean` checks all three seals, postcondition
  non-expansiveness, the scope of the outer update, and composition
  of the one-sided rules.

### Encoding differences

* **Lean idiom (2), lines 26–45,140–154,180–187,314–344 and the
  reduction inductions.** This file already chooses finite indices.
  Iris-Lean proves the pure universal law for every BI by classical
  logic (`BI/Extensions.lean:37`), so there is no separate
  `BiPureForall` argument. OFE equivalence is equality. The `Proper`
  clauses are distance or equality theorems, with `NonExpansive`
  instances for class search. `simExprInner_dist` factors the common
  pointwise congruence proof. `Iris/Fixpoint.lean` supplies the outer
  least-fixpoint distance lemma and keeps the body proof for
  `least_fixpoint_ne'` required by Rocq even though Iris-Lean's
  instance is unconditional (`BI/Lib/Fixpoint.lean:36–47`).
  At line 341, `sim_proper` gives congruence in all four arguments.
  `SimulirisTest/Slsls.lean` applies it with pointwise equality of
  value postconditions and equalities for the thread and expressions.
  Rocq's `setoid_rewrite` selects it when rewriting the projections
  of the zipped map in `simulang/log_rel_structural.v:95–98` and both
  borrow versions at lines 106–109. Lean rewrites by equality under
  `sim` directly. The same applies to `true_sep` in the case, loop and
  fork proofs in both borrow versions of `refl.v`.
* **Lean idiom (2), lines 265–275,898–902,1085–1089,1185–1190.**
  Each opaque `Stdpp.Seal` stores a term and its equality. The three
  public projections require those equalities to unfold. Lean leaves
  `liftPost` out of simplification by default. Local instances become
  ordinary exported instances at the end of the file. Lean can find
  them without Rocq's `Hint Extern` workaround.

## simulation/lifting.v

* Lines 7–129 use separate `PureStep` and `PureBaseStep` records.
  Pure execution permits zero steps. `pure_exec_ctx` remains an explicit
  theorem. `SafeImplies` extracts a pure fact after passing from pool
  safety through the filled expression to the hole.
  `SafeImplies.of_base_step` shares the singleton-pool argument of the
  three safety tactics. Each tactic still inverts its own language's
  base step. `safe_reach_pure` inducts on the execution from its first
  step.
  In lines 110–116 Rocq infers `Q : Type` in `@pool_safe_implies_app`.
  The opaque Lean declaration accepts a continuation returning either
  a proposition or data via `Q : Sort _`. This accounts for Rocq
  cumulativity (exception 2). The lifting test instantiates it with
  `Nat` and the non-atomic location proofs use propositions.
* Lines 143–182 pass from a pure step under a context to the class law.
  As in the Rocq type of `@state_interp_pure_step`, this takes no BI
  update or affinity argument. The source and target induction proofs
  then use their respective reduction step rules.
* Lines 184–372 retain the order of program, state and fork binders.
  The two-sided rule uses the matched branch with a reflexive prefix.
  The one-sided rules go through `sim_step_target` and `sim_step_source`.
  Source base reduction retains the extra update around the state
  interpretation and continuation. `sim_lift_call` uses empty contexts
  and the external relation on all possible results.
* Lines 386–512 instantiate `simExpr_paco` with a postcondition wand,
  thread equality and invariant. `simExpr_mono` sends the postcondition
  to the right of the join and the invariant to the left. The base
  rule inverts each target step. The pure rule uses both determinism
  laws. The two primed rules retain the universal postcondition with
  two boxed premises. Compare `simulang/primitive_laws.v:611–622`
  with `SimulirisTest/Lifting.lean`, which uses the ported `pure_while`
  step and the same guarded invariant.
  This is a client check, separate from the later SimuLang library rules.
* **Lean idiom (2), lines 17–47,69–74,128–132.** As in Iris-Lean's
  `ProgramLogic/Language.lean:400–447`, `Relation.Iterate` counts steps
  and `ReflTransGen` forgets the count. Iris provides the equivalence
  `Relation.ReflTrans_iff_exists_iterate` and both head-induction
  principles. `Std/Relation.lean` uses those principles to supply the
  std++ congruence lemmas. The context coercion is scoped. `PureExec`
  and `SafeImplies` use Iris proof mode class annotations. The known
  expression guides instance search. The pure fact, step count and
  result use semi-output parameters. The program and state are
  `uncheckedInParam` since a caller can supply them or leave them
  open. Treating them as Iris outputs rejects a supplied state and
  requires an instance to invent the program.

## simulang/notation.v

* Lines 4–21 implement the five coercions, four derived forms, literals
  and function names. Lines 25–57 give left-associated tuples in both
  scopes, both match orders and the unit literal. Lines 58–120 cover
  memory access, operators, loops, functions, binding, short-circuit
  connectives and option syntax. The commented-out CAS is absent.
  `SimulirisTest/SimuLang/Notation.lean` checks the constructor trees,
  including the distinct non-atomic and sequentially consistent orders.
* **Lean idiom (2), lines 4–120.** Lean cannot use the Rocq scope
  delimiters to distinguish tuple, integer, and program syntax.
  `sl(...)` and `sv(...)` use the quotation approach of Iris-Lean's
  `HeapLang/Notation.lean`. Bare names and strings are object names.
  In all three languages, `x` denotes the bytes of `"x"` even in
  generated syntax. Lean macro scopes and `«…»` delimiters are
  removed from the name. Use a host splice to supply a fresh name.
  Use `&` for a host term and `v(...)` to put a quoted value in an
  expression. `quot` and `rem` are scoped words because Lean rejects
  backtick-delimited atoms. Shift, quotient and remainder bind more
  tightly than multiplication (stdpp/numbers.v:505–508).
  At lines 104–108, `&&` and `||` inherit the levels of multiplication
  and addition. Both bind more tightly than equality and negation.
  `negateConjunction` checks both steps of `~ #true && #false` to
  `#true`. Chained stores group to the left. So do chains of shifts,
  quotients and remainders. Rocq 9.3 accepts these groupings with a
  level-tolerance warning. Use parentheses to make the grouping explicit.
  To check the levels, run
  `From simuliris.simulang Require Import notation. Print Grammar constr.`
  The printer uses canonical left-first match order. It takes the
  following operator into account when printing `if:` and `let:` so
  that the operator stays outside the final branch or body. Complex
  literals retain their host types so that e.g. `sl(#(i + 1 : Int))`
  elaborates with integer addition. The option syntax takes a load
  as its argument (`SOME !x`). Sequencing expands to anonymous binding
  independently of whether the `Seq` abbreviation is in scope.
  A function prints as the underlying pair because `Func` is a
  product abbreviation. The formatting and escape syntax differ,
  the constructors are the same.

## simulang/gen_val_rel.v

* Lines 12–40 take the three location laws separately and recurse
  structurally on the source. Two locations delegate to `locRel`.
  Other literal pairs require equality. Pairs use separation and
  matching injections recurse on their components. Persistence is
  conditional on persistence at every location pair.
* Lines 42–118 supply all nine inversion lemmas on each side.
  Lines 120–175 implement `val_discr_source` and `val_discr_target`
  as proof mode tactics and use them in both uniqueness proofs. The
  induction is on the second value with the first and third generalized.
  Only the location case uses the corresponding location law.
  The pair and injection cases consume the two opposing inversion
  lemmas before applying the induction hypotheses. The tactic tests
  recover a location relation in a pair and in an injection, as needed
  by the shape analysis in `gen_refl.v:50–61`.
* **Lean idiom (2), lines 13 and 120–146.** The `iProp` family uses
  Iris-Lean's `BundledGFunctors` and `IProp` directly. The local
  `val_rel` binding is a local notation, so the exported statements
  expose `genValRel`. The tactics accept hypothesis identifiers and
  rewrite equalities in the proof mode context. Their location arms
  put the residual resource back under the original name.

## simulang/behavior.v

* Lines 14–36 choose identical initial heaps from a common map of
  well-formed global values. The observation ignores the identities
  of two locations, distinguishes all other literals and recurses
  through pairs and injections. `ProgRef` uses the generic relation
  with entry name `main` and the unit argument.
* Lines 38–57 prove reflexivity by induction on the observed value
  and transitivity by induction on the third value. Both whole-program
  lemmas use their generic counterparts and equality of initial states.
* Lines 61–92 exclude administrative second-phase loads and stores
  from source syntax. `CtxRef` first checks the other function bodies,
  then the general context, then closure of both filled expressions
  under the same binder before inserting each body. Compare the exact
  order of introductions and uses in `simple_inv/adequacy.v:49–65`.
  `SimulirisTest/SimuLang/Behavior.lean` uses an additional proof for
  the intermediate body at the caller. No unrestricted transitivity
  rule for contextual refinement is assumed.
* **Lean idiom (2), lines 14–15,38–57,70–90.** `GMap.Forall` is the
  lookup predicate from stdpp/fin_maps.v:135–136. The two observation
  instances use `Std.Refl` and `Trans`. The specialized well-formedness
  notations are abbreviations. The source's three ordinary reflexivity
  or transitivity lemmas remain theorems with explicit binders.

## simulation/gen_log_rel.v

* Lines 27–70 separate `funcRel` from the boxed, source-indexed lookup
  in `progRel`. Union only requires the **target** tables to be disjoint.
  A left source hit determines the function immediately, whereas a
  right hit needs disjointness to rule out target shadowing.
  `progRel_refl_insert` treats the replaced function separately.
* Lines 72–148 take a paired map and require the value relation only
  at keys in the given set. A missing binding gives false. Domain
  inclusion keeps the persistence premise and uses `bigSepS_forall`.
  The insert proof separates the anonymous case, uses
  `bigSepS_delete_elim` at a named binder, then uses `bigSepS_impl`
  on the remaining domain.
* Lines 150–243 keep `threadOwn` independent of `valRel`. Closure
  uses the empty map in one direction and closed substitution in the
  reverse direction. Singleton elimination projects a paired singleton.
  Single-variable substitution still needs a reflexively related
  default. The absent case uses agreement on free variables with the
  empty map. The present case uses lookup, weakening and composition
  of substitutions followed by the insertion identity on each projection.
  `GMap.fmap` and its laws in `Std/FiniteMap.lean` use Iris's
  `PartialMap.map` via the previously proved insertion equality.
* **Lean idiom (2), lines 33–36,246–248.** Ordinary definitions
  `progRel` and `genLogRel` are opaque to reducible instance search.
  Neither is a simplification rule. The instances and lemmas explicitly
  retain `BIPersistentlyForall` and the other section assumptions of
  the checked Rocq types, including those in `@subst_map_rel_lookup`.
* **Lean idiom (2), simulang/lang.v:1306 and gen_refl.v:20–31.**
  `simpLang` is a transparent abbreviation of the language record.
  With a semireducible definition, the singleton substitution rewrite
  in `SimulirisTest/GenLogRel.lean` fails to match a value of type
  `simpLang.val` against `Val` at implicit transparency. The abbreviation
  keeps the identical fields and mixin. The test uses the two directions
  of the external-value equivalence, `sim_wand`, `substMap_singleton`
  and `genLogRel_singleton` in the function rule.

## simulation/closed_sim.v

* Lines 23–215 build the two fixpoints again. The inner disjunction
  has just base and step. A fork-free target step that leaves the
  source still uses the least recursion. A matched step and its
  spawned threads use the greatest recursion. The closed least
  fixpoint takes a two-argument non-expansiveness instance, and its
  unfolding takes the postcondition before the thread. Compare
  `closedLeastDef_mono`, which still takes the thread first.
* Lines 217–399 seal the result separately. `csimExpr` is a function,
  outside both notation classes. Its two-branch unfolding, coinduction,
  least induction and strengthening precede the basic rules.
* Lines 403–625 keep both local bind predicates and the recursive
  postcondition in the least induction. Parameterized coinduction
  still uses `cjoinExpr`, strong coinduction, and an induction that
  turns an intermediate post into a lock step or a final post.
  Both one-sided rules split a source prefix at its last step.
* Lines 628–693 use `csimExpr_coind` on the open simulation followed
  by `leastDef_ind` with `closedLeastDef simExpr`. The tables come
  from `progsAre`. For a call, pool safety under the source context
  and `safe_call_in_prg` supply the lookup after the prefix.
  `progRel` gives target reducibility. Inverting any target call then
  justifies a matched step under the source contexts using the pure
  step law, bind, monotonicity, function relatedness and the return
  continuation. The call corollary uses `sim_call_inline`.
  `SimulirisTest/ClosedSim.lean` checks sealing, elimination under
  irreducibility alone and the call rule on two singleton tables,
  the rule consumed at `simulation/adequacy.v:341–343`.
* **Lean idiom (2), lines 10–14,96–112,198–220,253–260.**
  As in slsls, pure universal introduction is available directly,
  and pointwise properness is expressed by equality and distance
  lemmas. The seal is opaque. The `NonExpansive₄` instance also
  supplies the unary version used in the coinduction rule. The
  additional `BIPersistentlyForall` premise is retained in the
  proofs and seal under the upstream section's `Type*` convention.

## simulation/fairness_adequacy.v

* Lines 27–162 use `PairPool.tgt` and `.src` for the two list maps.
  `mustStep` is the least fixpoint over a pool, finite set of outstanding
  threads and delay map. Its clauses are base, a finite source trace
  with stationary target, and matching every fair target step. The
  last clause contains no target reducibility assertion. `simPool` is
  the greatest fixpoint, restarting with every target thread and
  universally quantified delays. The two discrete instances precede
  monotonicity of the bodies, iteration and coiteration.
* **Lean idiom (2), lines 35–58,81–92.** `Std/Curry.lean` adds the
  stdpp left-associated triple, since Iris's three-argument OFE
  helpers use right association. The discrete set OFE is local on
  `GSet Nat`, following Iris's `TotalAdequacy` treatment of `CoPset`.
  This is the distance on `gsetO` in iris/algebra/gset.v:10.
  Lists and maps use the existing Iris instances.
* Lines 185–343 add values by least induction and preservation of
  each projection. `csimExprAllWo` omits selected indices. Its split,
  insert and append laws use `bigSepL_delete_cond`, both directions
  of an insertion via the accessor, and index addition (commuted
  because Iris-Lean places the offset second). Target stepping
  eliminates the value case and distinguishes stuttering from a
  prefix with a proper source step. `bigSepL2_alt` supplies the zip.
* Lines 344–499 keep the strong least induction on the selected thread
  inside the well-founded induction on outstanding threads. The value
  case uses source steps, weakening and adding values. For an active
  thread the third induction uses its delay. Stepping that thread
  without a source step uses least recursion. A proper match removes it
  using the set hypothesis. Another thread uses the smaller delay,
  the target-step lemma and reconstruction around the two holes.
  `csimExpr_to_pool` wraps these arguments in coinduction.
* Lines 503–690 retain even the satisfiability section arguments in
  the first five pure lemmas, as checked with Rocq's
  `Check @no_magic_values_step.` and `Check @threads_src_tgt.`
  The two no-magic-values results follow by contraposition from
  `activeThreads_step` and `activeThreads_steps`.
  `mustStep_sat` eliminates five existential witnesses after a least
  induction under update. Its postcondition keeps all four pure facts
  in one Lean conjunction. The local `hjoin` proves trace concatenation
  and the active-thread filter property for both recursive cases.
  Nonempty activity follows from the impossibility of a fair target
  step on values alone.
  The final proof coinduces on the source configuration, carrying
  the fair target, paired pool, safety and satisfiability witnesses.
  `SimulirisTest/FairnessAdequacy.lean` exercises the conversions of
  adequacy.v:179–187,215–234 with a framed satisfiability predicate.

## simulation/adequacy.v

* Lines 11–36 keep the language and simulation parameters before the
  update and affine classes. `msim` only needs the external predicate.
  Its lemmas require `Satisfiable`. Its arguments alternate target pool
  and state, then source pool and state, followed by the known-value
  set. The length lemma uses Iris's `bigSepL2_length`.
* Lines 38–187 use the paired insertion accessor and unfold the closed
  simulation at the empty context. `msim_after_source_steps` extracts
  the source execution from the update in the insertion and step
  proofs. Insertion takes a source prefix and adds one known index.
  Projection inverts the prefix on a source value. The step proof
  keeps the set fixed by value preservation in both cases and appends
  the spawned simulations after a match.
  The non-stuck proof extracts a target value or reducibility. The
  pool proof uses the right conjunct of `bigSepL2_alt` and
  `csimExpr_to_pool`.
* Lines 190–297 lift steps by trace induction. Safety follows by
  applying non-stuckness after this lifting. For divergence, target
  safety permits conversion to the coinductive and then the delay
  presentation. `msim_simPool` and both zip projections feed
  `simPool_preserves_fair_termination`. The return proof first executes
  target steps, finishes the source for every inactive target thread
  by well-founded set induction, then projects the desired values.
* Lines 300–354 correspond to `slsls_adequacy`. Compare Rocq
  `Check @slsls_adequacy.` with Lean
  `set_option pp.explicit true in #check @Simuliris.slsls_adequacy`.
  The initial relation, entry name, argument and observation come
  before the two programs. Both states are quantified inside
  satisfiability. The wand for the initial relation precedes the update
  and existential choice of a single `SimulirisGS` for all five
  conjuncts. The observation quantifies the source value first but
  applies both relations target first.
* The source safety lookup precedes the two `sat_forall` eliminations,
  `sat_wand`, `sat_bupd` and `sat_exists`. The initial `msim` uses
  `satFrame` with that observation and `open_to_closed_call` at zero.
  The three conclusions use `msim_fair_divergence`, `msim_return` at
  index zero with the framed observation, and `msim_safety`, in that
  order. These dependencies can be inspected in the elaborated body
  with `import all Simuliris.Simulation.Adequacy` in a Lean module
  and `#print Simuliris.slsls_adequacy`.
* `SimulirisTest/Adequacy.lean` applies the theorem at `isat` and
  SimuLang's `InitState` and `ObsVal` as in simulang/gen_adequacy.v:36–48.
  It assumes the resources after setup for each globals map. The
  language-specific setup proof belongs to that later file.

## simulang/tactics.v

* Lines 8–65 become `reshapeExpr`, `inv_base_step` and `solve_base_step`.
  In all three languages the callback tries the original expression
  first. It then exposes the outer constructor of a transparent
  definition. A left context uses the same result classifier as
  `sim_val`. For a pair of values the three choices are the whole pair,
  the left value, then the right value if both previous attempts
  failed. Compare the nested callbacks in
  `simulang/proofmode.v:711–712`. The head-step hints try `alloc_fresh`
  before ordinary constructors, as needed by `primitive_laws.v`.
  `solve_base_step` limits that search to the focused goal. In all
  three languages, `inv_base_step` tracks inverted hypotheses in each
  branch. Lean retains a classification proof if another hypothesis
  depends on it, so replacing it alone can repeat the inversion.
* Lines 71–303 give the second syntax, interpretation, reification,
  substitution and combination passes in `W`. Both correctness arguments
  use structural induction and supply the two motive lemmas used by
  `simpl_subst`. At lines 135–136 reification enumerates the map
  even if it was built from a list. Repeated entries for one identifier
  contribute a single key to the closure check. `listToMap_toList`
  justifies the conversion. The append and domain laws in
  `Std/ListToMap.lean` preserve inner-first lookup and the key set.
  For opaque fragments, `simpl_subst` and `log_rel` prefer an exact
  closure proof (equality in either direction or a bound by the
  empty set). Otherwise they use the most recent matching list bound.
  Evidence lookup cannot assign existing expression metavariables.
* Lines 306–366 distinguish the heuristic `W.freeVars` from the Boolean
  certificate `W.isClosed`. The latter rejects unknown fragments without
  a bound. For a known bound it checks submultiset inclusion, then uses
  its membership consequence. The substitution case uses the domain law
  and `freeVars_substMap`.
* Lines 367–406 use Lean elaborators for Ltac, the same exception 2 as
  for the other tactics. Lean callbacks and syntax quotations replace
  Ltac pattern matching and hint databases. Kernel reduction and
  simplification supply the computation proofs. At the combination
  step the two equations of `W.addSubstMap` reduce known lists. For
  an opaque map, its `toList` need not reduce to either constructor.
  In `na_inv/examples/data_races.v:417` the corresponding proof uses
  `W.toExpr_addSubstMap` and `listToMap_toList` for that case. The
  tactics check the resulting term against the requested type. Both
  spellings of the free variable function work. `solve_is_closed`
  uses `W.toExpr_isClosed_empty` when the certificate computes by
  reflexivity. Otherwise it proves that no identifier belongs to the
  free-variable set. This lets it combine bounds and ignore duplicates
  even when the submultiset test cannot establish closure.
  `SimulirisTest/SimuLang/Tactics.lean` checks
  cross-module invocation, context search, head steps, shadowing, nested
  substitution on open terms and rejection of false closure goals.

## simulang/class_instances.v

* Lines 6–58 prove the two value tests agree by case analysis on
  `toVal` and `toClass`. For the safety instances, specialize to the
  initial singleton pool and thread zero, exclude values, then apply
  `prim_base_step`. The [context induction](#simulationlanguagev)
  uses `fillItem_val_none`. The operand checks take evidence from
  either value classifier. They run in a fresh metavariable scope
  so evidence about one expression cannot choose another.
* Lines 60–201 split on the operator evaluation branches. Both quotient
  and remainder require a nonzero second integer. Lean calls the strict
  less-than instance `safe_implies_lt`. Its Rocq alias retains
  `safe_implies_ge`, the name at the pin.
  The call case recovers a function name. Heap operations keep the
  lock state, including the successor read count or write lock in
  phase two. Freeing requires the entire dynamic block.
* Lines 203–232 use the concrete instances under the order side
  condition, then `safe_implies_weaken` to remove heap facts at lower
  priority. **Lean idiom (2).** `Std/TCFastDone.lean` ports the small
  std++ assumption, symmetry and reflexivity search as a proof mode
  tactic instance. Search runs at a fresh metavariable depth so a
  hypothesis can prove the constraint without choosing a memory order.
  `ipm_backtrack` lets lookup continue when neither order hypothesis
  is present. The [backlog](BACKLOG.md) records what still prevents
  using Iris's standard solver. The tests infer
  the fact before comparing types. In particular, under
  `∀ P σ, SafeImplies φ P e σ`, the same `φ` must work for all states.
  Compare `simulang/primitive_laws.v:277–287` (a known state) with
  `simulang/proofmode.v:1093–1106` (a quantified state).
  Ordinary Lean typeclass search does not run the proof-mode tactic.
  For example, given `ho : o ≠ .na2`, Rocq infers the reader-count
  fact at line 206 directly in `pool_safe_implies` (lifting.v:94).
  In a Lean term supply `letI : Stdpp.TCFastDone (o ≠ .na2) := ⟨ho⟩`
  before the application. `SimulirisTest/SimuLang/ClassInstances.lean`
  checks this use as well as proof-mode inference.
* Lines 236–298 lift a single pure base step using witnesses for
  safety and inversion for determinism. Equality proves the evaluation
  premise from comparison safety and has higher priority. The loop
  unrolling remains a lemma, avoiding automatic unfolding.
  **Lean idiom (2).** As in Iris-Lean `HeapLang/Instances.lean:222–241`,
  only `pure_unop` and `pure_binop` use the declaration-local
  `synthInstance.checkSynthOrder false`. Lean's static check requires
  the result value to be fixed before the evaluation premise is solved.
  That premise stays explicit. No proof obligations change.

## simulang/logical_heap.v

* Lines 13–45 give the exclusive writer or additive reader count,
  the fraction/lock/value product, the authoritative finite heap,
  a ghost map of optional block sizes, and agreement on globals.
  `HeapBlockSizeRel` keeps the two different defaults for a freed
  block. It remains recorded, with an empty interval of live addresses.
* **Lean idiom (2), lines 19–34.** Iris-Lean's
  `Algebra/IProp.lean:26–62` uses a function on natural numbers for
  the bundle and omits finite concatenation and `subG`.
  `Iris/SubG.lean` represents the finite signature by a list of
  `GFunctor`s. Its inclusion chooses a matching slot for each finite
  index as in `iris/base_logic/lib/iprop.v:88–89`. Restriction to
  either summand and projection to an `ElemG` preserve the slot
  equality. A closed bundle uses the unit algebra beyond its prefix.
  `heapSig` has the three entries of `heapΣ` in order. Its middle entry
  is precisely the functor in `GhostMapG.elem`. The heap fractions
  use Iris-Lean's positive rationals and the ordinary additive CMRA
  of `Algebra/Numbers.lean:52–145`.
* Lines 47–96 seal the four predicates after fixing the bundle, the
  heap instance and the heap names. Each equation equates functions
  on the remaining arguments. `heapCtx` is transparent to proof mode.
  The plain vector remains a definition. Lean has no counterpart
  of the two Rocq `Params` hints for generalized rewriting. The unseal
  equalities and ordinary congruence serve this role (exception 2).
* Lines 111–174 use the pointwise finite-map laws, then agreement
  validity to recover global names in the context. Lines 176–353 use
  the same local notation, singleton product and exclusive writer
  contradiction. The fractional instances are for read count zero.
  The length premise of the vector operation gives `List.Forall₂`
  induction. Nonempty vectors use `Auth.bigOpL_frag` and
  `bigOpL_iOwn`, with the length equality and zip in the two-list case.
* Lines 355–469 maintain the exact dynamic-block interval by disjoint
  union and deletion. `heapBlockSize_inj` distinguishes a freed entry,
  the zero offset and the two possible nonzero signs. It compares
  both endpoints before concluding length equality.
* Lines 471–560 use `auth_update_alloc` and `auth_update_dealloc`.
  Both recurse on the tail at offset one. Allocation proves the head
  absent by commuting lookup over the list product. Freeing uses
  validity and exclusivity of a full share. The public rules update
  the block map separately and recover the relation and well-formedness.
* Lines 562–748 keep inclusion (arbitrary fraction) distinct from
  exclusivity (full fraction). Read updates use cancellation under
  both products and the right summand. Write updates use exclusivity.
  The non-atomic read and write rules each call both phases, with a
  universally quantified intermediate state in the continuation.
* Lines 750–784 allocate all three resources and split global cells
  by finite-map induction. Compare `primitive_laws.v:218–236,304,355–356`
  with `SimulirisTest/SimuLang/LogicalHeap.lean` for two initial heaps
  in a single signature and the allocation-to-free vector conversion.

## base_logic/gen_sim_prog.v

* Lines 10–50 keep the agreement resource, singleton signature, pre-class,
  named class and paired class. In `GenSimProgGS` the names are ordered
  target then source, the memberships source then target. `hasProg` uses
  the whole map. `hasFunDef` hides a program behind an existential, pure
  lookup and ownership. Only the latter predicate is sealed. The name
  precedes the body type in the definitions section. In the rule
  section both types precede the name, as in `Check @has_prog_agree.`
  The test applies this rule with all arguments exposed and uses
  `hasFun_eq` for each named membership.
* Exception 2 at lines 10 and 39–44. The pre-class and signature refer
  to the local resource, so `Simuliris.GenProgR` is protected. In a
  client importing `gen_sim_prog`, `Check @gen_sim_prog.gen_progR.`
  works and `Check @gen_progR.` fails. The Lean client tests both
  forms. Iris-Lean's discrete OFE wraps each function body in
  `DiscreteO`. `GMap.lookup_fmap` proves the pointwise lookup law and
  `GMap.fmap_injective` reflects equality using the constructor's
  injectivity. The map keeps the supplied lawful ordering
  as elsewhere in the port. `Pos.Countable.ord` supplies one for any
  countable key type. No equality or countability of the bodies is needed.
* At lines 25–30 the target projection is declared last. With
  ``Context {Σ : gFunctors} `{!gen_sim_progGS nat bool bool Σ}.``,
  `Definition pick : gen_progGpreS Σ nat bool := ltac:(apply _).`
  followed by `Set Printing All. Print pick.` shows
  `gen_prog_inG_target`. Lean gives that projection priority
  `default + 1` to break the tie. A named source or a distinct
  source body type still selects the source.
* Lines 55–94 use combined ownership validity before lookup injectivity,
  and distribute the persistent program across the map. The checked
  Rocq type of `has_fun_agree` omits the unused `Countable L` at line
  55. Lines 96–114 first allocate one named agreement and then invoke
  that lemma twice. The local `hG` in the first lemma fixes the
  class at the allocated name. `SimulirisTest/BaseLogic/GenSimProg.lean` tests
  heterogeneous tables, both lookup directions at the same type, and
  token distribution from a single signature as in
  `simulang/primitive_laws.v:231–236,560,573`.

## simulang/primitive_laws.v

* Lines 18–144 combine heap and program signatures. The invariant is a
  predicate of the source table, state and pool. The pure law quantifies
  over states with the same globals. Load, store, allocation, free and
  fork have separate support classes and state-independent instances.
  `sheapGS_simulirisGS` frames the two program tables and two heaps before
  using that law. The external relation is a separate field.
* Exception 2 at lines 18–34. Rocq priority 1 wins over 10. With both
  classes present, `Set Printing All. Check @sheap_init.` and
  `Check @simplang_adequacy.` show the projection `sheapG_heapG` of the
  quantified `sheapGS`. Lean priorities 1100 and 1000 respectively give
  this order. For the program membership, the Rocq search below goes
  through the named target entry. With just `SHeapGS`, Lean infers
  the same entry. With both classes present it would prefer the
  direct pre-class projection. `SHeapGS.progPreTarget` composes the
  target projections at priority 1100 to keep this choice. The
  tests check the heap and program choices by reduction.

  ```coq
  From simuliris.simulang Require Import primitive_laws.
  Definition pick_prog {Σ : gFunctors} {pre : sheapGpreS Σ} {gs : sheapGS Σ}
    : gen_progGpreS Σ string func := ltac:(apply _).
  Set Printing All. Print pick_prog.
  ```

* Lines 146–243 retain the four scalar and vector forms per side,
  program, size, freeable and global assertions. Scoped notation uses
  braces for fractions. Exception 2 at lines 182–185 uses `@ₜ` and
  `@ₛ` since ASCII `@t` and `@s` steal the prefix of explicit Lean
  applications such as `@targetRed_global` and `@sourceRed_call`.
  Abbreviations tie the names to the bundle of
  the result. `sheap_init` allocates both heaps and then the two tables
  before choosing a witness. The invariant remains universal inside
  that existential. It distributes tokens by `hasProg_all_funs` and
  obtains `progsAre` by two uses of `hasProg_agree`. The test
  `chooseAfterInit` exercises the order in `gen_adequacy.v:39–41`.
* Lines 245–579 derive target and source reductions from the corresponding
  lifting rules. Target allocation handles every permitted block. Source
  allocation uses `fresh`. Non-atomic target operations use the two heap
  continuations and source operations use two no-fork steps. Inverting
  loads requires the pair and reader count equalities from a repeated
  lookup, now in `inv_base_step` and its regression test. The source
  load restores the original map by `insert_insert_same` and `insert_id`.
  `writeThenRead` tests the non-atomic rules together.
* Lines 581–701 use call lifting, paired base-step lifting for fork, pure
  coinduction for two loops and base-step coinduction for the other
  three combinations. In each recursive case the invariant carries the
  next arguments. Program ownership gives the call lookup, and the
  pure-step law restores the source invariant. The two mixed directions
  accept the one-sided invariants of `simple_inv/examples/while.v:132,152`.

## simulang/proofmode.v

* Lines 1–440 give 40 rules in source order. Each side uses its own
  reduction rules. Nonempty simulation binds produce value simulations
  with expression continuations. The switches keep the thread and the
  target/source order. The two forms of each base rule distinguish
  an update already in the postcondition. The local definitions
  of the rewritten expressions at lines 13–30 remain in the equality
  premises, as in Stacked Borrows lines 13–30 and Tree Borrows
  EarlyProofmode lines 27–44.
* Exception 2 at the environment arguments in these rules. Iris-Lean's
  `IrisGoal` stores a tree of named hypotheses with the interpretation
  `Δ` as a separating conjunction. Rocq's `envs_lookup`, deletion and
  append equations are unavailable. Following Iris-Lean's HeapLang,
  `splitEntry` produces a checked `Δ ⊣⊢ Δ' ∗ □?b P` via `Hyps.removeG`.
  `Simuliris.lookup_split_boxed` proves the restoration wand with the
  same persistence flag on both occurrences, as in `envs_lookup_split`.
  `lookup_split` factors out the two cases used by loads and calls. A
  spatial entry is returned directly. The persistent case uses a saved
  copy. `replace_spatial` is the one-entry `envs_simple_replace_sound`
  used by stores. Free takes two splits and discards the freed size.
  At lines 185–254, the second split supplies the residual `Δ''`
  that Rocq defines locally by deletion. Freshness and hypothesis
  identities belong to the tactic. The rule accepts any certified
  split, so direct Lean clients need no syntactic environment or names.
* Lines 443–1071 cover the switches, evaluation, pure steps, binds,
  applications, calls and heap operations. Exception 2 for Ltac and
  tactic grammar throughout this file. All 54 notation forms use Lean
  syntax. Patterns are terms with holes. Lean abstracts the holes in
  each pattern and reopens them for each match. A concrete pattern
  cannot choose an existential program witness. Lemma arguments use
  proof-mode terms and allocation names are identifiers or `_`. The
  elaborators use `reshapeExpr`, IPM instance search and the corresponding
  rules.
  All three languages share
  [context search and inversion](Simuliris/Iris/LanguageTactics.lean),
  [judgment inspection, rule application and safety tactics](Simuliris/Iris/SimProof.lean),
  and [closing substitutions](Simuliris/Iris/LogRel.lean). Each
  language supplies its rules and the expression constructors that
  can be exposed.
  Qq patterns and instance search do not unfold ordinary definitions
  as far as Rocq conversion. `exposeStep` reveals the operation, binder,
  operator and direct value operands for pure steps and one-sided
  commands. This includes a named Boolean guard and the equality tag,
  which selects the `ValsCompareSafe` premise. See the named loop,
  `branch`, `equality` and `targetWriteRead` in the proof-mode test.
  All three languages use `solve_pure_sidecond` for pure steps. This
  includes the role of `solve_vals_compare_safe` at line 483. It tries
  Lean's `trivial` on the premise and then on either side of a
  disjunction. A single pure step can leave a premise. Repetition stops
  before an unresolved premise and skips steps that return the same
  expression. Unrolling a loop is explicit. Both `sim_pures` forms
  accept a blocked simulation or reduction and reject unrelated goals.
  Application poses a lemma once per attempt and searches evaluation
  contexts before the smart variant retries after pure steps. Each of
  `targetApplyCore`, `sourceApplyCore` and `simApplyCore` takes a
  proof-mode term and two callbacks, as at lines 758–829. The success
  callback receives the temporary hypothesis and can call `applyHyp`.
  Failure there restores the state for the next context. After all
  contexts fail, the other callback can step and invoke `retry ()`.
  Ordinary and smart tactics supply these callbacks. See the
  [tests](SimulirisTest/SimuLang/Proofmode.lean) for custom retries,
  backtracking and instance search after application.
* **Upstream correction (1), lines 808–829.** In `sim_apply_core`
  the pattern `sim_expr _ ?e_t ?e_s ?Q` at line 814 selects the
  thread index and the target for context search. With different
  contexts on the two sides, application fails even when explicit
  binding works. Run this example at the pin.

  ```coq
  From simuliris.simulation Require Import language.
  From simuliris.simulang Require Import proofmode.
  Section sim.
  Context `{!sheapGS Σ} `{sheapInv Σ}.
  Lemma repro (π : thread_id) (t u : expr) (Φ : expr → expr → iProp Σ) :
    ⊢ (t ⪯{π} u {{ λ a b, Fst (Val a) ⪯{π} Snd (Val b) [{ Φ }] }}) -∗
         (Fst t ⪯{π} Snd u [{ Φ }]).
  Proof.
    iIntros "H". Fail sim_apply "H". sim_bind t u. iExact "H".
  Qed.
  End sim.
  ```

  Replacing that pattern by `sim_expr ?Q _ ?e_t ?e_s`, as in
  `sim_bind` at line 710, lets `sim_apply "H"` close the goal
  directly. Lean's `SimProof.applyOnce` selects the target and
  source expressions in both `sim_apply` and `sim_smart_apply`.
  [The client](SimulirisTest/SimuLang/Proofmode.lean) checks these
  two contexts with and without an intervening pure step.
* Lines 430–440 and 517–525 (exception 2). `to_sim` and `sim_finish`
  also make conversions explicit where `iApply` in Rocq can match
  across the two interfaces. For example, omitting `sim_finish` in
  `sim_load_sc_public` (`na_inv/examples/derived.v:364–370`) leaves
  `simExpr (liftPost …)` where Iris-Lean's `iapply sim_value` expects
  `sim`. The evaluation rule checks the two expression equalities,
  then `tac_sim_expr_to_sim` or its converse passes the proof unchanged.
  The same conversion occurs at result postconditions in Stacked
  Borrows (`proofmode.v:170–179`) and Tree Borrows
  (`early_proofmode.v:184–193`).
* Lines 1073–1175 use the state-independent safety consequence, both
  safe-reach rules, and reflective substitution. The two Ltac
  side-condition solvers map to one Lean tactic, `source_stuck_sidecond`.
  It simplifies the language operations and uses `grind only` to reason
  about the whole proposition. A disjunction need not have a fixed
  provable side. Unlike the context-wide Ltac loop, `discr_source`
  splits and substitutes only the fields of the new safety fact. This
  also applies in both borrow models. `logRelSubstL` takes
  the last occurrences of free names as in stdpp without assigning
  unknown identifiers. It introduces related values and reverts them
  around the closed simulation. The two
  closure proofs are checked separately. The tests check the binder
  order, unknown fragments, both program tables, allocation freshness,
  size obligations and fractional loads. The sequence in
  `simple_inv/examples/paper.v:35–38` also works with abstract
  state-independent support and `genValRel`. The concrete invariant
  and contextual theorem require the later modules.

## simulang/log_rel_structural.v

* Lines 22–78. `LogRelStructural` requires well-formedness of the
  **source** head, its equality to the target head and a paired list
  of related immediate children. Expression induction establishes
  reflexivity. Each of the two context results uses reverse induction,
  the corresponding snoc law and fill over append. In the item cases
  the hole carries the induction hypothesis. The unchanged children
  use `genLogRel_refl`. Only general contexts can put the hole second
  or third in a ternary expression.
* Lines 80–117. `sim_refl'` applies `simExpr_wand`, specializes the
  reflexive relation to `mapZip`, rewrites both projections using the
  domain equality, weakens the substitution relation and eliminates
  `liftPost`. The primed form retains the free-variable inclusion as
  upstream even though only `sim_refl` needs it. The latter weakens
  the relation from the full domain and applies the primed result.
  `Std.FiniteMapZip` uses Iris map zip with the two one-way lookup
  premises of stdpp's projection lemmas. The tests use the second
  occurrence under fork and the projected substitution maps in
  `na_inv/examples/paper.v:163–179`, with arbitrary thread ownership.

## base_logic/gen_sim_heap.v

* Lines 22–76. `GenHeapGpreS` contains two ghost maps and one reservation
  map. `GenHeapGSNamed` takes both names as parameters. The paired class
  gives all four names and then the source and target memberships.
  Each heap interpretation existentially quantifies the metadata map
  with domain inclusion. `pointsto`, `metaToken` and `metaAt` retain
  separate seals at each named membership. The payload type and its
  countability instance remain inside the function sealed by
  `metaAtAux`. With different payload types, the encodings determine
  which assertions become equal after unsealing. For instance, `true`
  and natural zero both have code 1. See the
  [allocated heap proof](review/Metadata.lean) and [Rocq equality](review/Metadata.v).
  Compare the distinct implicit orders with
  `Set Printing All.` and `Check @pointsto.`, `Check @gen_heap_valid.`
  and `Check @gen_sim_heap_init.` in Rocq.
* Exception 2 at lines 22–45 and 80–87. As for the program map, the
  finite map order is explicit. The heterogeneous test derives it for
  a key without a built-in order. Iris-Lean's singleton heap uses
  `↦` globally, so these four local forms use `↦ₕ` and the named
  predicates. No second heap is selected by default behind this syntax.
* **Lean idiom (2), lines 69–76.** Use `open scoped Simuliris` for the
  stdpp encodings in [Countable](Simuliris/Std/Countable.lean).
  They implement stdpp/countable.v:142–248,273–306 for the primitive
  and composite payloads used here. The existing Iris-Lean instances
  for positives, naturals and lists already have the required code.
  The string instance for `Ident` (an abbreviation for `List UInt8`)
  takes precedence over generic lists. `Pos.instCountableList` selects
  the encoding for a Rocq list of ASCII characters explicitly.
  `Std/StringCode.lean` packs the bits of a byte in the order of
  stdpp/strings.v:36–95,131–135. The decoder groups bits eight at a
  time, with `posToString_stringToPos` proving the inverse law.
  For maps, `Std/FiniteMapFold.lean` enumerates the encoded keys in
  trie order before encoding the resulting list of pairs, as in
  stdpp/fin_maps.v:106–107,1403–1411. `GMap.ofList_perm` proves the
  inverse for every permutation of the storage order.
* Lines 99–155 use ghost-map validity, agreement, combination, exclusion
  and fraction updates under the seal. The general combining instance
  at lines 128–134 runs after the fractional rule and before the
  generic fallback. Lean uses `default - 15` as in
  `Iris/BI/Lib/GenHeap.lean:177–179` (exception 2). Subtracting
  Rocq's cost of 60 would place it below `combineSepAs_default`,
  leaving two separate assertions after `icombine`. Lines 159–214 split
  reservation tokens on disjoint masks and recover disjointness in
  the reverse direction from combined validity. Agreement first
  identifies the names and then the encoded values. Setting metadata
  uses a point in the namespace closure and a reservation update.
* Lines 216–302 allocate one value, a fresh reservation token and a
  persistent metadata entry. Bulk allocation uses insertion induction.
  Validation yields a pure lookup without an update. Value update uses
  that lookup to preserve the domain. The initial interpretation uses
  empty maps before bulk allocation. The paired initializer applies the
  named initializer twice. The tests follow `base_logic/gen_heap_bij.v:22–35`
  in selecting each membership explicitly, reject crossed ownership,
  and initialize both heaps from a single concrete signature.

## simulang/heapbij.v

* Lines 16–93. `HeapBijGS` gives a named `SetBijG` over pairs of blocks.
  `locRel` conjoins element ownership with offset equality, then uses
  agreement on both blocks to derive functionality and injectivity.
  Exception 2 at line 17 uses the scoped positive-code order for pairs,
  via the existing countability instance and its order laws.
* Lines 95–192. `allocRel` stores the optional size, both lists, the
  dynamic-block equivalence, and a lock state and optional share per
  index. Relatedness holds even at absent shares. The predicate on
  shares is pure. The read and write lemmas use block-size lookup,
  length and paired-list access. Only the full-share read promises
  equality of lock states. Write closes the accessor with both list
  updates. The `fullRead` test follows `simple_inv/inv.v:47–55`.
* Lines 193–249. Free uses block-size injectivity, `bigSepL2_exist`,
  `bigSepL2_to_sepL_right`, paired separation, and two calls to
  `heap_free`. The lists become empty and the size markers stay in
  the relation. `allocRel_P_holds` needs just the source context.
* Lines 251–375. Removal checks the source readers, splits the shares
  or proves that there are no readers, and updates the predicate away
  from the hole in the prefix and suffix separately. Return uses
  agreement and `heapPointsto_combine_0` when a share remains.
  `Iris.BigSepList` packages the repeated take/cons/drop equations via
  `bigSepL2_app_same_length`, including the offset in the suffix.
  `lendReturn` checks both cases in one proof.
* Lines 377–502. Access uses membership, set deletion and bijectivity
  to change the predicate on other blocks. Insertion first excludes
  both collisions via the respective full size tokens. It then extends
  the authoritative set and pairs the value relation with the combined
  vectors. The type of `extend` keeps `heapbijAuth` and `blockRel` intact,
  so introducing the new persistent element uses `blockRel_persistent`.
  Global insertion is finite-map induction with singleton vectors.
  The last result uses access and size exclusion.

## simulang/globalbij.v

* Lines 11–33. The chosen location relation covers source globals.
  Its persistence gives persistence of the interpretation. Source names
  need only be a subset of target names. The containment property is
  quantified over the source table, state and pool. The ordinary
  semireducible definition stays opaque to instance synthesis as in
  the final Rocq directive.
* Lines 34–69. `sourceRed_global'` opens the state interpretation,
  retains its resources and uses the source token to derive membership,
  target ownership and the relation at that name. `sim_global_var`
  reduces the source then the target. `logRel_global_var` invokes it
  under an arbitrary substitution and uses `liftPost_val`.
  Compare the global case in `pure_refl.v:42` and the test under fork.

## simulang/simple_inv/inv.v

* Lines 1–36. `SimpleGS` supplies the two projected instances.
  `simpleInv` existentially hides the bijection, fixes each optional
  share to `some 1`, and keeps the global relation. The pure-step and
  state-independence laws are identities. Containment projects the
  global conjunct. The external relation ignores the thread ID.
* Lines 38–192. Each order has its own proof from
  `sim_lift_base_step_both`, `pool_safe_implies`, `heapbij_access`
  and a full `allocRel_read`. As at lines 43, 64, 86, 115, 135, 155
  and 184, introduce the whole location relation as persistent before
  splitting it. Iris-Lean needs an explicit `rw [locRel]` between
  these two operations to expose the separating conjunction
  (exception 2). The SC load leaves the heaps unchanged.
  Non-atomic loads change the reader count in both heaps. Stores
  either write immediately or keep the old related values while
  taking the writer lock. The first non-atomic steps invoke their
  respective second-step results. The general rules split on order.
  `sim_bij_free` uses the source range and dynamic-block evidence
  with `allocRel_free` before inverting the target step.
* Lines 193–232. `sim_bij_insertN` uses `sim_updateSI`, the two
  freeable tokens and `heapbij_insertN`. The single-cell rule uses
  the singleton vector and separating conjunction laws.
* Lines 234–end (exception 2, as in `proofmode.v`). The three tactic
  lemmas take checked BI context splits. The Lean tactic supplies the
  name and freshness check for a new persistent entry. Load and store
  use `lookup_split_boxed` to reconstruct the environment before
  eliminating the persistence flag. Free uses `maybe_persistent` on
  the flagged relation, applies the continuation to the remaining
  environment and only then eliminates the flag. It removes even
  a persistent entry, matching `envs_delete true`.
  The tactic syntax is scoped to `SimpleInv`. Tests cover name clashes,
  unequal orders, a store followed by a read through the same persistent
  bijection, continuation resources and the insertion followed by
  a read used in `simple_inv/examples/paper.v:95–99`.

## simulang/hoare.v

* Lines 10–23. All three predicates box the wand from the precondition
  to the corresponding expression simulation or one-sided reduction.
  The notation uses Lean binding powers (exception 2) and preserves the
  input order, direction markers and BI parsing inside both delimiters.
  The tests include the base argument of
  `simple_inv/examples/derived.v:73–77` and both one-sided base rules.

## simulang/gen_refl.v

* Lines 11–67. Function relatedness uses the stated external relation
  in both directions, `sim_wand` and `genLogRel_singleton`.
  Well-formed values exclude literal locations. The local non-value
  lemma unfolds call classification. Unboxedness uses the source
  discriminators a second time inside either injection.
* Lines 68–161. `smart_sim_bind` combines `sim_bind` with `sim_wand`.
  The variable uses lookup and both projections. Let weakens the
  substitution, relates the bound values and extends the substitution
  under the binder. The std++ `binder_insert_fmap` counterpart in
  `Std/Binders.lean` follows the same binder split. Simplification keeps
  `subst'` intact at an unknown binder so `subst'_substMap` still applies.
  Calls and binary operations bind the right argument first. Nonzero
  divisors come from source safety. Equality uses unboxedness, then
  functionality and injectivity. Offsets use the offset law.
* Lines 162–297. Conditional and loop tests discriminate the source and
  then the related target. The loop uses `sim_while_while` with the thread
  assertion as invariant. Pairs, projections and injections use the
  corresponding value cases. Each match branch separately performs
  substitution under its selected binder. The variable, unary operator
  and two projections drop the persistence hypothesis as upstream.
* Lines 298–396. Fork and each heap operation take an explicit simulation
  rule for an arbitrary postcondition. The store premise quantifies the
  source value first. The final rule lifts related values. See the generic
  tests for nonpersistent locations, binders and a comparison after a load,
  and the use of these premises in `simple_inv/refl.v:19–47`.

## simulang/gen_adequacy.v

* Lines 7–15. `genValRel_obs` inducts on the target, splits on the
  source and combines both observations for a pair. Only the
  location/location case forgets the literal identity.
* Lines 17–51. `simpLang_adequacy` uses `slsls_adequacy` at `isat` and
  `sat_mono`. It opens the common initialization, calls `sheap_init`,
  then gets the invariant and location relation from the premise.
  `bigSepM_sep_eq` assembles both heaps' cells and size tokens.
  Only after the second update does the proof supply the simulation
  instance and obtain the observation from the external relation.
  Compare the instantiation in `simple_inv/adequacy.v:22–46`.

## simulang/pure_refl.v

* Lines 16–55. `pureExprHeadWf` and `pure_logRel_structural` cover the
  same fourteen heads, eliminating unequal heads before splitting the
  paired list of subproofs. Globals require the containment premise.
  The test applies `genLogRel_refl` to a pair containing a global and
  rules out literal locations, loads and calls at the head.

## simulang/simple_inv/refl.v

* Lines 11–47. Split source and target by head, eliminating unequal
  heads. Discharge pure cases with `pure_logRel_structural` using
  the bijection's functionality, injectivity, shift and global laws.
  Calls use the external relation. Fork uses `sim_fork` and
  `sim_wand`. Allocation performs both reductions, inserts the two
  vectors and proves the replicated relation by induction after
  `bigSepL2_replicate_left`. Free uses the paired tactic. Load and
  store apply the corresponding rules to the two continuations.
* Lines 49–73. The reflexivity and context results instantiate the
  generic structural lemmas. Function compatibility uses
  `genLogRel_func` with the trivial thread resource. All three are
  used to handle the caller and its existing table in adequacy.

## simulang/simple_inv/adequacy.v

* Lines 11–46. The pre-instance splits the combined heap and bijection
  signature. `progRel_adequacy` applies generic SimuLang adequacy at the
  supplied signature, initializes the empty bijection under the update,
  then packages the heap and bijection instances. It inserts all globals
  in the same bijection and retains the two name tokens and pointwise
  global relation in the invariant.
* Lines 48–65. `logRel_adequacy` uses `isat_intro` and well-formedness of
  the initial values. `progRel_refl_insert` separates the new function
  (context and given relation) from the other bodies (reflexivity).
  The closure premise is applied to the actual filled expressions.
  Compare the test at an open variable and every paper example below.

## simulang/simple_inv/examples/paper.v

* Lines 15–122. Keep the quadruple and logical proof separate. Example
  2.1 forwards a load. Example 2.2.1 retains ownership across a call.
  In 2.2.2 the locations escape. Both proofs transfer them to the
  bijection before the call, then use the paired load and source safety
  for the addition. The Lean `discr_source` tactic applies
  `sim_safe_implies` here and exposes both operand facts.
* Lines 124–209. Example 2.3 binds the first projection, obtains a pair
  by source safety and relates both components. A second use of source
  safety establishes the nonzero divisor. Both proofs reduce the
  divisions before removing the unreachable branch.
* Lines 210–305. Example 2.4 moves the target read outside the loop.
  `sim_while_while` carries both values and both deallocation tokens.
  After the condition call, safety forces a Boolean. The true branch
  performs the body call and restores the invariant.
* Lines 307–345. Each contextual theorem instantiates `logRel_adequacy`
  with `GFunctors.bundle simpleSig` and the corresponding logical proof.
  The external test `secondUnderFork` applies `ex_2_1_ctx` to the second
  of two identical occurrences. It checks context well-formedness and
  both closures and obtains `ProgRef` for the caller's extended table.

## simulang/na_inv/na_locs.v

* Lines 14–74. The reachability lemmas use one SC step or both phases
  of a non-atomic access. Store first extracts the source fact from
  safety. In the combination operation, `none` means conflict and
  `some none` means no record. Compatible reads add positive rationals.
* Lines 75–188. Commutativity and associativity split the nested options
  and use the corresponding rational laws. The list inductions isolate
  one thread, distinguish other readers from absence, and handle a change
  via `ExtTreeMap.alter` at the selected key. Insertion and deletion are
  special cases, using the equality with the Iris partial-map operations.
* Lines 190–251. `AllocRelPred` constrains the remaining optional
  share. `HeapAgree` compares only locations present in both heaps
  outside the exclusion set. `NaAltExec` retains a safe alternative
  pool, a state-independent reachability witness, heap constraints and
  equality of globals. `NaLocsWf` uses a covering list per thread,
  allowing extra entries. The exclusion set filters this list.
* Lines 252–444. Each conflict proof first brings two distinct threads
  to the two accesses. Load/store conflict follows from taking the first
  non-atomic step in the alternative thread. For free, take the actual
  free step and use `lookup_freeMem_some` and the source range to exclude
  either alternative access. Step, fork and pure preservation keep
  separate hypotheses, including the same-thread pure case.
* Lines 446–583. Combined-state bounds follow from precisely these
  conflicts. A new exclusive witness enlarges the exclusion set. A read
  preserves it. Deletion keeps the covering list. The external test
  uses the read bound at an empty current record as in `na_inv/inv.v`.
* Lines 584–765. Store, load, allocation, free and fork separately
  consider the selected thread and its peers. SC store reconstructs
  the list from the map. Allocation uses freshness in the larger used
  set, disjointness and the left-biased union lookup in both heaps.
  Fork appends an empty map. `NaLocsInL` covers the source block of
  every recorded cell. The redundant subset premise of
  `na_alt_exec_mono` and safety premise of `na_locs_wf_load` are retained.

## simulang/na_inv/inv.v

* Lines 14–115. `NaGS` combines the named heaps, block bijection and a
  ghost map from thread IDs to maps of outstanding operations. `naBij_access`
  keeps the global invariant and uses `heapbij_access` to focus on one
  block pair. To close it, new entries must be covered and all other
  blocks must preserve `AllocRelPred`. The store support instance is
  specific to the first non-atomic phase.
* Lines 123, 163, 214, 272, 367 and 416 introduce the persistent
  location relation before exposing its block and offset components,
  as in [the simple invariant](#simulangsimple_invinvv) (exception 2).
* Lines 116–238. The two exploit rules use pool safety, ghost lookup,
  the corresponding combined-state lemma and `allocRel_remove_frac`.
  A read splits the remaining share. `read_complement` proves the
  subtraction equation for Iris-Lean's positive rationals via
  `Qp.ofRat?` (exception 2, the counterpart of stdpp's partial
  subtraction). The default is one. Release uses `allocRel_add_frac`
  and the deletion equation. The private insertion and deletion lemmas
  factor the repeated different-location and map-domain subproofs.
* Lines 239–481. Non-atomic operations acquire, reduce the source and
  target, then release. The sequentially consistent store retains the
  continuation premise under both contexts. Read and free check the
  combined permissions. Fork extends the sequence with an empty map at
  the old pool length and applies `allocRel_mono` blockwise. The
  zero-based sequence facts used by ghost lookup, update and insertion
  are in `Std/MapSeq.lean`, proved for Iris-Lean's `FiniteMap.map_seq`.
* Lines 482–538. Insertion uses `NaLocsInL` to rule out outstanding
  entries on a fresh block. Both disjointness rules use the source
  block-size resource, with the value case first. The external test
  carries a second outstanding reader through a load and checks the
  support instance boundary.

## simulang/na_inv/refl.v and adequacy.v

* `na_logRel_structural` uses the pure cases before call, fork,
  allocation, free, load and store. These cases carry the thread's
  empty map. The fork moves from lifted expression simulation to
  value simulation via `sim_finish`. Well-formedness excludes second
  phases in user programs. The three corollaries instantiate the
  generic theorems.
* `NaGpreS` and `naSig` add the map resource after the heaps, programs
  and bijection. `progRel_adequacy` initializes the bijection and
  ghost map for the single initial thread, inserts the globals and
  splits off its fragment at zero. `logRel_adequacy` uses contextual
  closure on the inserted function and reflexivity for the old table.
  The external test instantiates the closed signature on a load of
  an open variable.

## simulang/na_inv/readonly_refl.v

* Lines 8–50. `ReadonlyWf` permits allocation. The list at lines
  21 and 25 has left-nested products, so the outer second projection
  is the fraction. `NaLocsInPointstoList` checks a source entry
  against its target and share. For an entry
  already held, `sim_bij_load_pointstolist` uses the indexed list
  accessor, injectivity, and both load reductions. Iris-Lean's
  accessor returns a list update, so `list_insert_id` restores the
  list at the same index. With no entry the proof uses `sim_bij_load`.
* Lines 52–83. `readonlyThreadOwn` retains the evidence, map and list
  together. The structural proof invokes the pure cases and handles
  allocation by replication and load by the preceding lemma. External
  tests check allowed and forbidden heads and coverage at an arbitrary
  positive share.

## simulang/na_inv/examples/paper.v

* Lines 14–115. The quadruple and the logical proof of the first
  optimization each establish the future store, execute both stores,
  split on aliasing, read the source and release exclusivity. The
  logical proof first obtains locations through safety and the value
  relation. `discr_source` uses the appropriate safety implication.
* Lines 119–197. `load_na_log` handles an arbitrary read-only expression.
  It looks up the open variable, weakens the substituted domain, applies
  `sim_refl'` with `readonly_logRel_structural` and a one-element
  resource list, and recovers both points-to assertions before release.
  `mapZip_fst_snd` supplies the projection and recombination equality.
* Lines 204–401. `hoist_load_both_log` takes one share for the
  accumulator input and, only when distinct, a second for the loop
  bound. As in Rocq the first substitution pair closes the program's
  `y`. Each branch separately applies `sim_while_while` with the
  corresponding invariant. Source comparison, target discrimination,
  and source arithmetic safety determine exit and iteration.
* Lines 404–432. Each contextual result uses the closed `naSig` bundle
  and `logRel_adequacy`. The external `composeLoads` test combines
  `ex_2_1_ctx` and `load_na_ctx` using two different contexts and
  the same intermediate function. It discharges read-only syntax,
  context well-formedness and free-variable conditions separately.

## playground/fixpoints.v

* Lines 3–93. `Lattice` takes an explicit binary order and an independent
  equivalence (`HasEquiv` at proposition level). `PreOrder` uses
  `Std.IsPreorder` at that supplied relation. `AntiSymm` concludes
  equivalence, which need not be equality. `IsEquivalence` adds
  instance search to Lean's `Equivalence`. `Mono` requires a known
  function. The bounds of the two-element equivalence classes give the
  meet and join laws. A `semiOutParam` lets a supplied relation select
  the lattice, as in the [two-order client](review/Clients.lean).
  If the order is omitted, `Lattice.inferOrder` uses the ordinary
  instance for the carrier. Lean resolves this default at the end of
  elaboration (exception 2). To apply a pointwise bound immediately
  to its arguments, specify `leq` or bind the proof first, as in
  [the fixed-point tests](SimulirisTest/Playground/Fixpoints.lean)
  and the two projections of the induction step in `PureThreadpoolSim`.
* Lines 94–224. The greatest construction takes the supremum of
  post-fixed points, the least takes the infimum of pre-fixed points.
  The parameterized rules use `mono_paco` and `mono_copaco`, the
  corresponding fixed-point laws and order compatibility. Lines 225–326
  instantiate propositions and pointwise relations, carrying existential
  image witnesses through the pointwise bounds. The last two lemmas
  retain their asymmetric monotonicity hypotheses.
* Exception 2 at the global instance and notation commands. The
  proposition and function equivalences and the order notation are
  scoped to `Simuliris.Playground` to avoid changing clients' use of
  `≈`. No order is imposed on arbitrary Lean functions. The external
  test separates the least and greatest solutions of one relation.

## playground/language.v

* Lines 6–229. A separate class uses a stateless step, decidable value
  predicate and value exclusion. `PoolStep` uses a list split, then
  `pool_step_iff` derives lookup and replacement. Active indices use
  indexed pairing, filtering and projection. The fair trace requires
  delay coverage at every step, including the empty trace.
* Lines 230–342. Three native coinductive predicates capture single
  steps, nonempty traces and rounds covering the active threads.
  `fair_div_active_threads_steps` nests induction on a decreasing set
  and the chosen thread's delay. Lines 343–564 build the counters
  backwards, filter active threads and use the independence of each
  visited index from its final delay. `Classical.indefiniteDescription`
  supplies the opaque trace witness as in the generic fairness
  development.
  `fair_div_alt_inv` and the two coinductions give `fair_div_iff`.
  The client checks a looping thread and a value with no successor.

## playground/pure_threadpool_sim.v

* Lines 11–179. `SimExpr` nests the two playground fixed points. The
  inner relation allows only fork-free target stuttering. The matched
  branch checks the no-fork prefix, equal lengths and zipped relation.
  The introduction and inversion rules unfold those same fixed points.
* Lines 180–474. `MustStep` carries the remaining obligations and
  delays. The least fixed point permits completed pairs to be restored
  using value preservation on each projection. `projected_lookup`
  factors the repeated lookup argument, also used by `lookup_pool`.
  Non-stuttering steps explicitly zip spawned threads.
* Lines 475–755. `simExpr_to_pool` uses the greatest post-fixed point
  rule, strict subset induction, `lfp_strong_ind` and delay induction.
  The stuttering case projects both sides of the meet. The two step
  cases in `simPool_unfold_fair_div` share the same prefix concatenation
  argument, including `no_magic_values_steps`. The final result uses
  `simExpr_to_pool`, pool-level preservation, coinduction on rounds
  and the previous file's fairness equivalence. The client supplies a
  self-loop with an actual divergence witness.

## simulang/examples/sum.v

* Lines 14–31 give the four constructors of `ValRelPure`, the lifted
  relation, trivial invariant and state independence. Both instances
  have only the functor bundle parameter. Exception 2 uses scoped
  instances because Lean's shared package imports multiple incompatible
  choices of the heap invariant. Open `Simuliris.SimuLang.Examples.Sum`
  to select this one.
* Lines 35–99 keep the tags, function bodies and both tables. In
  particular the expression `"diverge"` in both calls is a variable.
  `mul2_sim` uses source safety for the injection and the integer, then
  inverts the relation for each. At lines 67–82 (exception 2)
  `simpl_subst` exposes the source match for instance search. Lean
  cannot infer `irred_unless_match` on the unreduced substitution.
  In both branches `source_pures`, `to_sim` and `sim_finish` give the
  same intermediate goal as the second Rocq `sim_pures`. The source has
  selected its arithmetic operation and the target still tests the tag.
  The last `sim_pures` computes the tag comparison and both results.
  `client_sim` takes two target calls,
  one source call, then `sim_call` on related arguments and
  `liftPost_val`. As at the pin, the target binding for `inj1_enc` is
  an independent premise. Only the source table lists it. Tests check
  both lookups, tag discrimination and the right branch of `mul2_sim`.
  No program adequacy claim follows from these tables here.

## simulang/na_inv/examples/data_races.v

* Lines 16–68 reach the write by passing both reads and addition using
  source safety, `safe_reach_load` and `safe_reach_pure`. The paired
  execution uses exclusive ownership through the final source load.
* Lines 70–382 retain both alias cases of hoisting two reads, then
  hoisting one. The two-reader case obtains the second read from the
  unrolled guard. Each `sim_while_while` invariant carries all four
  freeable resources through another iteration and spends them on exit.
* Lines 384–565 keep the one-iteration unrolling with the unknown
  guard restricted to `n` and `i`. Both `sim_refl` applications use
  read-only structurality with the same zipped substitution proof.
  The first uses an empty collection. Only after the true branch
  reads `m` does the loop carry a singleton. The proof uses
  `sim_bij_freeable_ne_val` before insertion and returns the borrowed
  permissions after both frees. Each of the three contextual results
  uses `logRel_adequacy`. Tests instantiate a two-variable guard
  and reject a writing guard.
* `simulang/tactics.v:135,246–303` is exercised when a binder is
  crossed after closing the guard. In `simpl_subst`, use the existing
  key membership and `W.toExpr_addSubstMap` laws to simplify maps
  with multiple entries without unfolding an unknown list to a stuck
  match. The regression is in `SimulirisTest/SimuLang/Tactics.lean`.

## simulang/na_inv/examples/remove_alloc.v

* Lines 11–71 give both open expressions and `remove_alloc_sim`.
  Keep the three `ExprWf` and three free-variable bounds. Each of the
  three `sim_refl` steps uses `na_logRel_structural` and the same
  singleton map argument. The middle step retains the value relation
  across the third expression and the final source load and free.
  The client writes through `n` in the last expression.

## simulang/na_inv/examples/program_transformations_in_weak_memory_models.v

* Lines 12–140 give all twenty elimination terms and the five proved
  rules. The numbered variants are examples without additional
  theorems. `E_WaR_sim` reaches the write through the load and let step
  before acquiring exclusive ownership. `E_IR_sim` pairs a target value
  with a source load.
* Lines 141–379 keep the eight global-variable terms and four proofs.
  In both cases of `R_RR_sim`, use `sim_bij_load_pointstolist` for the
  other read, retaining the possibility of overlap. The other rules
  use distinct names. The SC-first branches of `R_WW_sim` and
  `R_WR_sim` use `safe_reach_store`, the continuation context of
  `sim_bij_store_sc` and the reachable operation after that store.
  `R_RW_sim` instead passes a load to reach the second (NA) operation.
  Clients instantiate both read orders with the same name and the
  SC/NA write-read reordering with different names.

## simulang/na_inv/examples/derived.v

* Lines 23–188 preserve the six simulation rules followed by six
  rules per side. Binding, focus, framing, source safety and pure-step
  coinduction use the corresponding underlying rules. Rocq `Check`
  confirms the unused thread argument of target bind, frame and pure, the
  unused proposition parameters on some heap rules and the unused
  postconditions on the simpler loop, fork and call. These stay explicit.
* Lines 189–288 give the private heap and call triples. Source SC store
  uses `sim_bij_store_sc_source` with empty thread ownership.
  `target_store_sc` ends in `Abort` in this file and has no exported
  theorem. The client checks absence by name. Both sides retain the
  full allocation sizes, including the natural-to-integer conversion.
* Lines 289–416 use `sim_paco` for `sim_while`, then `sim_wand` twice
  and source safety for `sim_while_simple`. Global variable, bijection
  insertion, fork, call and public operations retain their original
  resources. Both public stores and both public frees repeat the
  target unit equality. This limits what their statements say about
  the source result. The port deliberately preserves that wording.
* Lines 417–450 lift the three exploitation rules, including the
  original-state lookup in each reachability premise and the fraction
  selected by the collection entry on release. The client frames a
  load for an arbitrary collection and spends a size-two freeable token.

## simulang/simple_inv/examples/heap_test.v

* Lines 9–64 and 65–114 keep `FixBI` and `BijTest` distinct, with five
  tests in the trivial setting and six with `SimpleGS`. Exception 2
  scopes the trivial instances to `FixBI`, as for the tagged sums.
  The first free-vector test spends different sizes. The insertion
  proof supplies both size tokens and the private cells before
  invoking the paired store. The last three exercise the tactics.

## simulang/simple_inv/examples/reorder_malloc.v

* Lines 11–56 allocate on the source first, use source safety to
  classify the continuation, then cross the allocations at the two
  calls to `sim_bij_insert`. The continuation receives a related pair
  in the original argument order. The contextual corollary uses
  `logRel_adequacy`. The client binds both initial values in its
  context, leaving only the continuation parameter.

## simulang/simple_inv/examples/while.v

* Lines 11–105 retain a base literal argument to `loop_test` and
  natural counters in the results. Both multiplication invariants
  use integer subtraction after coercion, including when the current
  counter exceeds the initial one. Each one-sided induction preserves
  both cells and rewrites the accumulator using distributivity.
  `mul_sim` matches a primitive multiplication while `mul_sim'`
  starts from its value. Tests exercise both with seven and eight.
* Lines 107–166 give the local source discrimination tactic, input loop,
  recursive function and both coinductive comparisons. The tactic uses
  the same proof-mode instance search as the general one but leaves
  the safety fact as a premise. The two proofs use `sim_while_rec` and
  `sim_rec_while` with the cell on opposite sides, matching external
  calls before reestablishing the invariant.

## simulang/simple_inv/examples/derived.v

* Lines 24–225 give `safe_div_int_nonzero`, both expression and value
  versions of binding and framing, coinduction and both families of
  one-sided rules. The value rules use `sim_bind` and `sim_wand` from
  the simulation library, the primed rules use their expression analogues.
  As in the non-atomic file, the target bind, frame and pure rules
  take the unused thread ID. The client passes it to `target_frame`
  between the target and the postcondition.
* Lines 226–310 preserve the explicit arguments, including the order
  premise and thread ID in `target_store`, whose conclusion always
  uses SC. A client applies it with the NA1 parameter and checks SC.
  The source version concludes at its order parameter.
* Lines 311–405 give both loop rules, globals, insertion, fork, calls
  and public operations. As in the non-atomic file, the public store
  and free postconditions repeat the target equality. A client frames
  a load at an arbitrary order with the value rule.

## base_logic/gen_heap_bij.v

* Lines 8–45 define the pre-instance, named instance, authority, elements
  and invariant over two independent key and value types. The ordered
  keys use the same countability and map convention as `gen_sim_heap.v`.
  With explicit value types or heap evidence, `semiOutParam` preserves
  the constraints in both classes. For a location-only assertion, each
  class has a default that infers the value types and named heap
  together from the available bijection (exception 2). If only one
  value type is given, the first two defaults retain it in the search.
  The [heap examples](review/Clients.lean) use two bijections on the
  same locations and select between named heaps even with identical
  value types. A caller can still give the exact instance with
  `(g := ...)` and `(hb := ...)`. Open `Simuliris.GenHeapBij`
  for the generic `↔h`, separate from SimuLang's block and offset rule.
* Lines 46–113 derive both uniqueness laws from agreement. Access uses
  membership and `bigSepS_delete` to open and restore a single pair.
  Insertion proves absence on each side from `pointsto_valid_2` and
  `DFrac.valid_op_own` before extending the authority and inserting
  in the separating conjunction. At lines 108–110, the local type of
  `extend` keeps both assertions in the Simuliris vocabulary, so
  `#Helem` uses `genHeapBijElem_persistent` from line 47.
* Lines 115–134 allocate the empty authority by name before packing
  the instance. No other module at the pin imports this file. The
  client uses byte-string and natural keys, Boolean and natural
  values, inserts into a fresh bijection and re-closes the accessor.

## stacked_borrows/helpers.v, type.v and locations.v

* Helpers lines 10–85 retain the domain and lookup inductions and the
  two different fold laws. Lines 86–123 keep the optional order separate
  from comparison of map keys. `Stdpp.sqLE` supplies that relation as an
  explicit parameter to the preorder and partial order classes. At lines
  111–250 the Rocq `Proper` instances become implication lemmas (exception
  2, as for the simulation library). The `List.Sublist` inductions follow
  both possible cons cases. The recursive indexed search in
  `Std/ListMisc.lean` keeps the successful element with the first index.
  The iff at line 130 supplies both directions used by `steps_progress.v`
  line 323 and `steps_retag.v` lines 546 and 607. Keep it distinct
  from `Stdpp.list_find_Some` at stdpp/list_misc.v:111–127, used
  for example at steps_access.v:12 and steps_progress.v:604. The
  latter takes the earlier lookup before the bound.
* Type lines 11–182 distinguish one-cell references from recursion into
  the referent. Product sizes use a left fold, unions use a maximum and
  sums add the leading tag. `type_elim` recurses by `tnodeSize` with
  three membership bounds. For lines 184–266, Lean mutual recursion
  names the local list equality and its proof and the inner induction
  on encoded children (exception 2). `type_beq_correct` decides equality,
  while `typeOfTree_toTree` justifies the six original tree codes.
* Type lines 268–627 preserve separate traversals and shift proofs for sums
  and references. In each product case `foldl_fmap_shift_init` transports
  the offset and the entire result list. Sum entries include the outer
  sum at zero. Reference entries stop at the pointer. Lean elaborates
  recursion under a list fold by well-founded recursion (exception 2).
  Imported clients can rewrite by constructor equations such as
  `tsize.eq_2` or `tsize.eq_def` where Rocq reduces by computation.
  The test takes a reference through both a sum and a product. Compare
  the product and freeze inversions in `steps_progress.v` lines 538–544
  and 687–688.
* Locations lines 13–49 retain positive blocks paired with signed offsets.
  Both variants of associativity and zero are available, including the
  natural offsets used in `steps_progress.v`. The instances are scoped
  to this language since the pair is a type abbreviation (exception 2).

## stacked_borrows/lang_base.v, notation.v and expr_semantics.v

* Lines 21–193 of the base define call and pointer identifiers through
  the 20 expression constructors. Lines 194–300 distinguish scalar lists,
  places, singleton function pointers and calls. In particular `toCall`
  accepts either form of result. Nested recursive list operations are
  named separately in Lean (exception 2). See `isClosedList_eq_all`
  and, for expression substitution at lines 14–45, `substList_eq_map`.
* Notation lines 8–113 use Lean lists, coercions and quotations
  `sb(...)`, `sbt(...)` and `sbr(...)` with `~` splices (exception 2).
  The chained stores accepted with a level-tolerance warning at
  line 76 associate to the left. The result-scope sequencing
  forms produce expressions, and the
  array-style value notation also produces an expression. The expansion
  of `Box<T>` really is a mutable **raw** pointer at line 54, while
  `PointerKind.boxPtr` remains a distinct constructor. The case branches
  for a conditional are ordered false, true. Lean cannot run a tactic as a
  type class hint. `solve_closed` handles computation and membership facts.
  Structural instances propagate `Closed` for inference on syntax. A
  symbolic membership hypothesis can be passed through the tactic
  explicitly, as in `closesKnown`. No claim of identical hint search.
* Expression semantics lines 14–332 keep substitution distinct from
  sequential binder-list application. Only general contexts reach
  through fork, while and case branches. The case branch context retains
  both sides of the chosen occurrence. All three head decompositions
  follow the source child order. See their consumer in `lang.v`.
* Lines 333–474 preserve non-complementary scalar comparisons, separate
  decisions, field traversal, the optional read accumulator and freshness
  by permutation of domain elements. In `fieldAccess` at line 422,
  the fixed-size guard compares integer casts while subtraction stays
  on naturals, as in `Set Printing All. Print field_access.`
  Lines 475–558 keep pure steps with
  a function table separate from memory steps with an emitted event.
  The allocation constructor expands the local binding of the fresh pair
  inline because a Lean constructor must end in the inductive application
  (exception 2, lines 537–542). The test applies `MemExprStep.alloc`
  directly to the result type with its local binding restored.
  The expression layer permits a failed copy without an
  access premise. `bor_semantics.v` lines 408–415 supply the respective
  success and failure checks on the stack. See `successfulAndFailedCopies`
  and `danglingComparison` for both kinds of nondeterminism.

## stacked_borrows/bor_semantics.v, parallel_subst.v and lang.v

* Borrow semantics lines 18–175 search the stack top first. Inactive
  permissions, active protectors and removal checks use three different
  predicates. Reads disable unique entries, writes remove an incompatible
  prefix, deallocation checks all active protectors and the range traversal
  works from the high end down. Compare the two outcomes for the same
  stack in `readDisables` and `writePops`.
* Lines 176–362 retain the frozen-region accumulator and the left-to-right
  traversal of non-frozen products. Lean mutual recursion names the
  inner list function `visitLR` (exception 2). `visitsMiddle` checks the
  accumulated offsets and the final frozen action. Shared-read-write
  grants insert at the compatibility boundary. Retagging a nonempty
  raw reference increments the counter even for an untagged result.
  `Check @retag_ref` with all printing enabled shows a left-associated
  result triple. The visit accumulator is right-associated. Lines 363–433
  keep the tag checks and eight instrumented rules, including no stack
  change on a failed copy.
* Parallel substitution lines 9–148 use the nested expression recursor
  to prove `expr_ind` with the original premise order, then induct over
  branches and maps. Substitution contains results, including places.
  The inner map wins collisions. Lines 149–271 keep the branch set fold
  in its original order and commute substitution with free variables by
  single substitution followed by map induction. See
  `substMapList_eq_map` and `freeVarsList_eq_foldr` for the nested recursion
  equations (exception 2).
* Language lines 16–293 keep the two records, closedness lemmas, both
  result cases and the explicit Boolean decision with list recursion.
  In `isClosed_subst` (lines 41–49), the second motive of `Expr.rec`
  proves the statement for a list of branches. It corresponds to
  the list induction inside Rocq's local fixpoint. Lean generates
  this nested recursor from the syntax (exception 2). Tree Borrows
  uses the same pattern at lang.v:38–46 and in the substitution
  exchange at read_read_reorder/read_reorder.v:91–107.
  The twenty tree codes include 23 for fork and 24 for while. The five
  discrete OFEs work for arbitrary step indices as in `Check @stateO`.
  Lines 297–465 use separate inversions of the pure and memory steps.
  The impure constructor shares exactly one event with `BorStep`.
  Lines 466–548 use reverse induction on evaluation contexts and the
  parallel substitution laws for `borLangMixin`. The import tests use
  the generic primitive-step API to invert a call with a place argument,
  lift a fork and derive a denied copy with a poison list of the right
  length. The last test consumes the failure premise checked separately
  by `failureExcluded`.

## stacked_borrows/tactics.v, defs.v, steps_foreach.v, steps_list.v and steps_access.v

* Tactics lines 5–73 use scoped Lean tactics, with Qq context search,
  inversion by constructor cases and `solve_base_step` for the two hint
  entries (exception 2). Search first tries the whole term, respects the
  right-to-left evaluation order and backtracks on a failed match.
  In both borrow models, `ClassInstances` publicly imports `Tactics`
  so `prove_safe_implies` can invoke `inv_base_step` in a client.
  Both `solve_base_step` and `prove_safe_implies` operate only on the
  focused goal. Tests check this with sibling goals, as well as a
  nested place, rejection of descent into a fork and inversion of a
  call-initialization step.
* At line 39 of both borrow tactics files the Ltac pattern repeats
  `?T` for the type of a place and the type of the retag (the two sizes
  in Tree Borrows). This excludes a valid left context. The preceding
  `of_result` case and the definition of `RetagLEctx` impose no such
  equality. Lean accepts independent arguments (correction 1). The
  [Stacked](SimulirisTest/StackedBorrows/Tactics.lean) and
  [Tree](SimulirisTest/TreeBorrows/Tactics.lean) tests reconstruct the
  original expression with `fill` by reflexivity.
* Definitions lines 9–78 keep the four active fields of `StateWf`.
  Extensional set equivalence is Lean equality via `LawfulSet.ext`
  (exception 2). The separate memory tag and duplicate item predicates
  are absent from those fields in the pin as well. The initial state
  has one active call and next call number one.
* The range lemmas in steps_foreach lines 7–269 use `List.range'` for
  `seq`. The proofs process the highest index first for `forEach` and
  shift the base address for initialization. Steps_list lines 7–202
  use an explicit preorder on `TaggedSublist` and Lean's `Trans`
  instance (exception 2). A disabled entry still needs matching tag
  and protector. The uniqueness proof uses the filtered list of tags
  and permutation of the first matching item to the head.
* Steps_access lines 7–266 retain the search witness, separate read and
  write prefixes, unchanged suffix and range lookup cases. The proof of
  `memoryDeallocated_delete'` has a second induction relating the end
  deletion to the right fold. The list search failure rule in
  `Std.ListMisc` translates std++'s `list_find_None` with universal
  quantification over members for `Forall` (exception 2). Compare
  `readPreserves` with steps_wf lines 82–100, where the same two range
  lemmas supply stack and nonemptiness fields. `deallocBlocked` uses
  the full-stack condition even when a protected item lies below the
  write grant.

## stacked_borrows/steps_wf.v and steps_progress.v

* Well-formedness lines 8–240 split zero-size allocation from nonempty
  allocation. The counter advances in both branches. Memory and stack
  domains are coupled by the insert and delete folds. Both kinds of
  successful access use the access lemmas, and a failed read leaves
  the state alone. Lines 241–554 prove the grant and freshness laws
  before lifting to ranges. `TaggedSublist.tagFreshStack` transfers
  freshness along the tag witnesses already proved for replacement,
  removal and access. The monotonicity instances on predicates use
  implications with ordered arguments in Lean (exception 2).
* Lines 555–831 carry the two sizes of an unfinished visit separately.
  Lean's mutual induction principle for `visitFreezeSensitive'` and
  `visitLR` supplies the two motives of the Equations eliminator
  (exception 2). It generates separate frozen and non-frozen branches
  for unions, products and sums. The three inductions prove offsets,
  unchanged locations, then well-formedness using the earlier two.
  Lines 832–959 instantiate the splitting premise with `TagFresh` and
  dispatch retagging on pointer and retag kinds. `base_step_wf` uses
  each of the eight step lemmas and excludes the silent event by
  memory-step inversion. See `wellFormedInContext` and `zeroSizedAlloc`.
* Progress lines 9–208 keep the exact block premise for deallocation.
  The two read inductions use `readMem.go.induct` (exception 2). The
  second invariant relates the accumulator to cells at signed offsets
  before the current address. `readAfterWrite` uses the converse and
  the prior file's write lookup theorem. Lines 209–481 retain distinct
  read and write preconditions, the first matching index and the
  source's explicit well-formedness premises even where unused. The
  allocation and deallocation interfaces supply the same base steps
  required at steps_refl lines 44–61 and 127–138.
* Lines 482–838 carry the indexed visit invariant through both
  subintervals and use the size identity in the product case.
  `grant_is_Some` keeps the stronger access premise for shared
  read-write grants. Progress for retagging uses a frozen block,
  and the step requires a live call. `retagPreserves` composes that
  result with the general step theorem. These progress lemmas give
  sufficient preconditions, without claiming progress for every term.

## stacked_borrows/steps_retag.v, steps_inv.v and class_instances.v

* Retagging lines 1–329 lift active protector preservation through
  removal, replacement and range access. As for tagged sublists,
  `activeLE` supplies an explicit preorder for each active call set
  (exception 2). Lines 330–663 distinguish disabling on read from
  removal on write, including the backward search for the first
  incompatible item. The private helpers `tagged_not_in_tail` and
  `disabled_nodup` factor repeated filtered-list arguments.
* Lines 664–822 establish top-of-stack and counter laws, including
  unchanged raw pointers and empty ranges. Lines 823–1154 use the
  two-motive visit induction again with a relation on old and new
  lookups. This version of `visitFreezeSensitive_stacks_unchanged`
  lives under `StepsRetag` to distinguish the earlier unary theorem
  (exception 2, Rocq file namespaces). Lines 1155–1795 split grants
  on shared read-write permission before lifting each conclusion
  separately. Enabled old tags can be traced backwards. Head and
  active read-only preservation require survival. The active-call
  theorem gives survival for a protected entry. See the client tests
  `protectedEntrySurvives` and `sharedRetagActive` for the uses at
  steps_refl lines 574–578 and inv_accessors lines 921–933.
* All seven inversion proofs use `inv_base_step`. A denied copy
  returns poison with unchanged state. End-call inversion retains
  the active call premise, as checked before and after the step.
  The tactic reduces `toValue` for known values and abstracts coerced
  result indices before Lean's dependent elimination. This retains
  Rocq's equations for `of_result_value` and `of_result_place`
  (exception 2, class_instances lines 90–126).
* The inserted `of_result` coercions in steps_inv lines 4–23,
  class_instances line 20, examples/lib line 18 and steps_refl line 269
  are explicit in the Lean statements. In particular, `sim_copy_public`
  uses a plain target value and a coerced source result. For the
  simplification in tactics lines 49–67, `inv_base_step` reduces
  `ofResult_val` and `ofResult_place` only on known constructors.
  Unfolding a variable result too early hides the premise used by
  the safety rules (exception 2). See `copyNewPlace` in the StepsRefl
  test for the rewrite with `← ofResult_place` before `iapply` and
  the reduction with `ofResult_val` in the continuation.
* Pure executions use the safe and deterministic halves of
  `pure_base_step_pure_step`. As at class_instances lines 45–65,
  the projection and case results are fixed by the explicit lookup
  premise. The two instances alone use the same local synthesis-order
  exception as SimuLang's operators (exception 2). Both are tested.
  Equality has no pure rule and `pure_while` requires explicit use.
  The safety tactic uses the reflexive pool trace, context induction
  and `prim_base_step` before inversion. It uses `to_val_of_result`
  for a symbolic operand and `language_to_val_eq` and
  `fillItem_no_result` in the context induction. All three low-priority
  weakenings use `safe_implies_weaken`. As at steps_opt line 205,
  `retagInThread` obtains the strong conjunction via instance search
  and `pool_safe_implies` under a context.

## stacked_borrows/tkmap_view.v

* Lines 14–81 encode local, unique and public by the same nested
  exclusive sums. Only the last branch uses unit with its duplicable
  core. `tagKindO` supports arbitrary step indices. **Exception 4**
  applies to the algebra and view proofs at lines 24–478. Iris-Lean's
  Csum, Excl, Agree, Heap and View files at the pin use
  `local stepindex Nat`. Other step-index types are lost there.
* **Lean idiom (2), lines 82–478.** In `Check @tkmap_view_alloc.`
  the key, equality decision and countability precede the value OFE.
  `tkmapView_alloc` and the other view declarations keep this order.
  Iris-Lean's `GMap` uses `Std.ExtTreeMap`, so the view takes a lawful
  comparison in place of the countability argument. This also admits
  uncountable ordered keys. `allocateCountableKey` derives the order
  and its laws from `Pos.Countable`. Above that class's universe,
  `Pos.Countable.lawfulEqOrdOfInjective` and `allocateEncodedKey` do
  the same using just the injectivity of the positive encoding.
  Neither route restricts the universe of the value OFE. The ghost
  signature below keeps the separate `Pos.Countable` premise.
* Lines 82–217 use the custom `tkmapViewRelRaw` on maps of pairs.
  In particular, `tkmapViewRelRaw_mono` uses pointwise inclusion,
  agreement and `tagKindR_incl_eq`. `IsViewRel.ofMonoInc` converts
  Iris-Lean's order premise to inclusion and supplies its extra
  left-projection law. The converse of `tkmapViewRel_exists` inducts
  on the fragment with the absent-key invariant.
* Lines 82, 90, 148, 181–205 and 477 (exception 2). The local canonical
  structure becomes a relation and an `IsViewRel` proof. The local
  `tkmapViewFragUR` instance supplies the fragment algebra to the
  relation and its views. These names occur in public definitions, so
  Lean uses `protected` to require qualification. As with
  `Local Existing Instance` in Rocq, the relation discreteness proof
  becomes an instance only after the relation section and only inside
  this file. Lean infers the view OFE directly. The public
  `tkmapViewR` and `tkmapViewUR` instances supply the view ORA and
  UORA. The client recovers the same fragment algebra by inference
  and infers the finished algebra's discreteness. Neither relation
  instance is available to client inference.
* Lines 221–359 use Lean's non-expansiveness classes and congruence
  in place of Rocq's Params and Proper machinery (exception 2). All
  OFE equivalences are equality in Iris-Lean, including for the
  separate `_L` statements. The direction-dependent `IsOp` instance
  uses the scoped synthesis-order setting of Iris.HeapView.
  As at line 256, unfolding the authority lets instance search
  find the view and owned-fraction instances. Lines
  361–478 use the three frame-preserving view rules and disjoint
  map induction for bulk allocation. Deletion and replacement require
  an exclusive kind. `tkmap_view_make_public` is aborted at line 450
  and the functor construction through line 563 is commented out.
  Neither contributes a Lean rule.
* Lines 566–812 use the same one-slot signature and two sealed
  predicates at each key type, value type and ghost instance.
  As for Iris-Lean's GhostMap, discrete values use
  `DiscreteO` to avoid fixing the OFE of the user's type (exception 2).
  `tkmapDiscrete_injective`, `fmap_injective` and the lookup, insertion,
  deletion, union and big-operator laws transport the results to the
  unwrapped map. Strong allocation uses `PredInfinite.exists_ge`.
  The client `allocateLocalTag` uses empty allocation, local insertion
  and lookup as in `logical_state.v:1342` and `inv_accessors.v:186,246`.
  Separate tests cover public duplication, local
  non-persistence under instance search and the absent aborted rule.

## stacked_borrows/logical_state.v

* **Lean idiom (2), imports at lines 4–14.** `StepsProgress` is a
  public import here because `tagTaintedInterp_taggedSublist` exposes
  `TaggedSublist` from `StepsList` in its type. A private import would
  hide that name in Lean's module system. Both languages reach it
  through `steps_progress` and `steps_wf`.
* Lines 13–234 give the two classes, five-entry signature and state
  relations parameterized by an arbitrary scalar relation. As in the
  Rocq section, `stateRel` itself needs no ghost-state class. Its domain
  equality runs from source to target. The projection lemma reverses
  it. Public writes change both heaps. The two private-write proofs
  keep their distinct target and source premises.
* Lines 237–544 separate call protection, conditional control of a
  location, ownership, per-tag domain agreement and tag interpretation.
  `Std/FiniteMapLookup.lean` supplies the domain calculations over
  Iris-Lean's partial-map difference and left-biased union. The
  notations use `@@`, `↦t[tk]{t}`, `↦s[tk]{t}` and their array forms.
  Line 547 becomes `t $$ᵏ tk` (exception 2). Plain `$$` parses a
  proof-mode application such as `iapply bigSepM_mono $$ Hpub` as a
  tag token. This change affects syntax only.
* Lines 560–868 keep separate public-call and tainted-tag maps.
  `pubCid_endCall` isolates the call with the big-separation deletion
  law, recovering its empty call-set token before rebuilding the map.
  At lines 651–693, `pubCid_persistent` justifies introducing the
  public-call token. Unfold `pubCid` only at ghost-map lookup or when
  framing the newly persisted element. The same steps apply to Tree
  Borrows at logical_state.v:695–737.
  Retagging uses preservation via membership and the change in the
  next tag. `Print is_fresh_tag.` exposes an integer comparison at
  line 754. `IsFreshTag` keeps the casts and the retag proof applies
  `Int.ofNat_le`. `borInterp` keeps both interpretations outside `borAuth`
  and requires well-formedness on both sides.
* Lines 872–1075 retain the recursive array map, the two lookup
  directions, update in head-first order and insertion in tail-first
  order. The client `allocateAndCheck` uses a fresh tag to insert
  a poison-filled target array and check every offset by lookup
  (inv_accessors lines 184 and 249).
* Lines 1077–1287 relate arbitrary target scalars to source poison.
  Target poison forces source poison. Tests check both directions
  with pointers. `indexedPublicPointer` uses the total lookup of
  steps_refl line 475 followed by pointer inversion. Both lookup
  proofs use the persistent big-separation characterization and a
  length bound. In `Check @value_rel_lookup.` and
  `Check @value_rel_lookup_total.` with all arguments printed, both
  sides of the bound are coerced to integers (lines 1210–1232).
  `Int.ofNat_lt` recovers the list-index bound in each proof.
  In `Std/ListLookup.lean` total lookup is `l[i]?.getD default`.
  `list_lookup_total_of_lt` connects it to partial lookup directly
  from the index bound used in both borrow languages.
* Lines 1289–1377 combine the borrow and program signatures.
  `sbor_init` allocates the six maps in order, initializes both
  programs, supplies the four empty witnesses and proves program
  agreement from both persistent authorities. The second heap-view
  allocation uses the same signature slot as the first. The two name
  fields are populated in constructor order as at the pin. Client
  tests synthesize the pre-class from `sborSig` and recover
  `borInterp` and `progsAre` from the initialized instance.

## stacked_borrows/inv_accessors.v

* Lines 21–235 preserve both fresh blocks, the domain facts and the
  allocation split between old and new entries. The equality lemma at
  line 30 is `InvAccessors.freeMem_dom` to distinguish the membership
  lemma in StepsAccess. `borInterp_alloc_local` takes the two resulting
  well-formedness proofs as premises. It rules out the next tag from
  the three maps, inserts two poison arrays, inserts the local token,
  and reconstructs the taint, public-call, state, call and tag relations.
* Lines 237–390 give three read accessors per side. Ordinary control
  is conditional. Local and protected reads yield heap agreement and
  ownership at each index. Source protection follows separately by
  `locProtectedBy_source`.
* Lines 392–857 distinguish the three kinds in the incompatible write
  argument. The Proper instance becomes `stateUpdMem_proper` with its
  relational premises (exception 2). Lean rewrites by equality and
  function extensionality. The four array writes induct on the new
  value, update the tail first and use the matching single-cell rule
  and `stateUpd_writeMem_head`. The protected source rule still uses
  the call map, transfer of protection, domain equality, ghost update,
  private source update and protected authority. `protectedWriteChecks`
  combines target read, write, stack extraction and unchanged-stack
  access as in steps_opt lines 885–901.
* Lines 860–1153 handle deallocation, the new reference and preexisting
  tags separately. The private retag contradiction uses nonzero size,
  the reference grant, `grant_access1` and `priv_pub_access_UB`.
  The public read test transports a source access using stack and
  call equality as in steps_refl lines 392–401. The last four lemmas
  have no ghost-state or postcondition parameters after section
  generalization. Read includes public ownership. Write requires
  local or unique ownership.

## stacked_borrows/steps_refl.v

* Lines 20–213 distinguish values, places and general results, then
  lift paired allocation and free. Public allocation inserts only
  the tag and leaves the two tagged heaps unchanged. Free recovers
  the source range and stack operation from safety. It uses inactive
  protectors on the deallocated range to preserve the call map.
* Lines 215–503 keep the read control update, copy and write separate.
  Copy uses `safe_implies_copy_place`, inverts the target step in both
  branches and pairs failure with failure, yielding a replicated
  poison value by induction. Success proves public access at each
  index via `priv_pub_access_UB`, then uses `pubLoc_lookup` and the
  two read equations. Write uses `valueRel_lookup_total` for changed
  cells. Both proofs transport active protectors. The client
  `copyNewPlace` binds allocation to copy (refl lines 331 and 444).
* Lines 505–663 retain both resulting-state well-formedness premises.
  Only a changed, tagged result inserts a new public entry.
  `sim_retag_public` obtains the active call and source retag from
  safety, proves target progress, inverts the actual step and supplies
  both `base_step_wf` proofs to `borInterp_retag_public`.
* Lines 665–880 preserve the empty call-set token, publication through
  `sim_updateSI`, and both end-call proofs including their separate
  deletions. The public path needs source membership and uses
  `pubCid_endCall` to recover the token. `callThroughPublic` follows
  refl lines 121–135 under an end-call context. `callThroughOwnership`
  checks the same term via `sim_endcall_own`.
* Lines 882–920 use `sim_lift_call`, paired pure while-step
  coinduction and the fork base steps. The child is related at any
  thread ID using the result relation.

## stacked_borrows/steps_opt.v and primitive_laws.v

* StepsOpt lines 25–498 retain two retag updates and their simulation
  proofs. Both obtain public access from `privLoc_UB_retag_access_eq`,
  recover the two arrays, allocate the new tag at its mutability-specific
  kind and keep the persistent part for immutable references. Only the
  function-entry rule changes the call token. `seqLocSet_elem` and
  `retag_fnEntry_item_active` establish protection for its new range.
* Lines 501–624 remove protection through `sim_updateSI`. A removed
  location becomes public using both protected reads and the value
  relation. The one-cell rule instantiates the array rule. The last
  update erases an empty entry.
* Lines 627–953 retain the critical related-value premise for a paired
  unprotected write. `sim_write_unique_unprotected` uses source safety,
  the no-change access proof and two ghost updates. The two local and
  two protected write rules instead apply the respective read and
  write accessors on one side. Their continuations receive the array,
  optional call token and tag in that order.
* Lines 954–1331 keep separate local and protected copies and the
  possibility of poison for `source_copy_any`. The deferred target
  proof inducts on length, tests stack membership, excludes an enabled
  duplicate using `stackItemTaggedNoDup_eq` and records a failed access
  with `tagTaintedInterp_insert`. The source proof uses
  `tagTaintedInterp_lookup` to exclude that case on success. On failure
  any same-length target refines the poison array. The test
  `deferredPair` uses both rules in the order of examples/opt1.v:172–183
  without the intervening call.
* Lines 1335–1532 use `borInterp_alloc_local` and delete the two tagged
  arrays in `borInterp_free_local`. The one-sided call rules use
  `hasProg_hasFun_agree` and the pure call step. PrimitiveLaws lines 1–6
  re-export both sets of rules. Its test imports this module alone and
  composes allocation, free and the value rule.
* Exception 2 at steps_refl.v:9 and steps_opt.v:9. Both Lean modules
  publicly import LogicalState because Lean's module system requires
  the declarations appearing in exported signatures (including
  `SBorGS` and `scRel`) to be public dependencies. Rocq uses
  `Require Import` there. Thus LogicalState is also visible on importing
  either step module directly. Both keep InvAccessors private.

## stacked_borrows/proofmode.v

* Lines 13–180 retain the 25 evaluation, pure-step, base, bind and
  conversion lemmas. Exception 2 for `envs_entails` as in SimuLang's
  proof mode. The interpretation of the IPM environment is `Δ`. No
  hypothesis splitting is needed in these rules. The value, place
  and general-result heads have separate proofs with and without a
  basic update. The two simulation binds use `sim_bind` on results
  and `simExpr_bind` on expressions respectively.
* Lines 185–546 (exception 2 for Ltac). Use `open scoped SimProof`
  inside StackedBorrows or open `Simuliris.StackedBorrows.SimProof`
  elsewhere. The switch, finish and bind tactics use the matching
  lemma with a checked assignment. Both borrow modes keep abstract
  `ofResult` expressions intact when simplifying. Their result tactics
  recognize these through transparent wrappers. For `sim_val`, each
  side is classified independently. A pair of values or places uses
  the corresponding specialized rule. A mixed pair uses the existing
  general result rule, so no equality of result constructors is
  required. A single pure step can leave a condition. Before `PureExec`
  search, `exposeStep` reveals operation and binder constructors,
  including a singleton scalar in a projection index, case, dereference
  or binary operation. A let can bind a named
  `ofResult r` even when `r` is abstract. See `selectIndex` and
  `namedSteps` in both borrow models.
  Repetition requires all conditions discharged, and while
  unrolling is explicit. The application forms take focus
  terms followed by `using`, an Iris proof-mode term, `as` and the
  introduction patterns. Only the final subgoal gets those patterns.
  Tests cover projection, case, result binding, two local copies,
  and stopping at a negative projection index.
* Lines 473–493 and tree_borrows/early_proofmode.v:486–506.
  `sim_bind_base` accepts a Lean rule term, including a local proof or
  partial application. Both borrow models use the same
  [rule application](Simuliris/Iris/BindRule.lean) (exception 2).
  The conclusion fixes the selected target and source fills. The two
  equations identify their context functions and the remaining premise
  becomes a proof-mode goal. This also works with reordered binders or
  contexts specialized in advance. Invalid specializations and extra
  premises fail. At the whole goal `sim_bind` and `sim_bind_val` do
  nothing, as upstream. Lean's `sim_bind_base` always applies the
  supplied rule. Even for two empty contexts it can change the
  continuation, and an invalid rule is an error.
  The [paired clients](review/Clients.lean) exercise local rules.
* **Upstream correction (1), line 563.** The `source_red` pattern
  has two arguments. It needs three (simulation/slsls.v:900–901).
  This also affects tree_borrows/early_proofmode.v:576. Replacing
  `source_red _ _` with `source_red _ _ _` lets the tactic apply
  `source_red_safe_implies` after `to_source`. Lean matches the
  judgment directly. `impossibleFreeSource` checks this in each
  language. To reproduce the failure at the pin, run the following
  with either proof-mode import.

  ```coq
  From simuliris.simulation Require Import lifting.
  From simuliris.stacked_borrows Require Import proofmode.
  Section Probe.
  Context `{!sborGS Σ}.
  Lemma impossibleFree π e (Φ : expr → expr → iProp Σ) :
    ⊢ e ⪯{π} (Free (of_result (ValR []))) [{ Φ }].
  Proof.
    to_source. Fail discr_source.
    iApply source_red_safe_implies. iIntros "%H".
    destruct H as (? & ? & ? & ?). discriminate.
  Qed.
  End Probe.
  ```

  For Tree Borrows replace `stacked_borrows Require Import proofmode`
  with `tree_borrows Require Import early_proofmode`.

* Lines 554–628 (exception 2). `discr_source` synthesizes a consequence
  independent of state and program and splits just the resulting facts.
  The two reach tactics use the selected evaluation context.
  At line 623, `log_rel` uses Lean's ordered set of free identifiers.
  It substitutes in reverse order so clients introduce the variables in
  ascending byte order. For example, `twoVariableGoal` introduces the
  pair of results for `b` before the pair for `x`. The Rocq tactic uses
  stdpp trie order. Changing this order affects `iintro` patterns only.
  The [Tree Borrows semantic folds](Simuliris/Std/FoldOrder.lean) still
  use the order of the Rocq operations.
  To model computation under program constructors, `log_rel` reduces
  transparent expression helpers, branch lists, binders and identifiers
  before substitution. It stops at symbolic results and keeps
  `Ident.ofString` intact. Reducing that spelling to the first
  byte would prevent `iapply` from matching `newPlace_safe_reach`.
  Without the helper reduction, the nested `let` client `variableGoal`
  would leave a substitution over the call of `innerLet`.
  The tactic applies `genLogRel_subst` with poison for
  each variable, rewrites singleton substitutions, and proves the
  premises of `genLogRel_closed` by simplifying free variables before
  reverting the introduced names. For each unknown result the proof
  uses `freeVars_result` (parallel_subst.v:201–203). This performs
  the same two cases as the `destruct` at line 627 without duplicating
  the entire remaining goal for every combination of result shapes.
  The `variableGoal` client exercises the opening sequence from
  examples/opt1.v:56–57. For nested substitutions, `subst_result`
  participates in this closure proof only. The program still contains
  substitutions on unknown results. As in examples/opt2.v:66, clients
  can rewrite just the source result at the safety premise. Both
  borrow proof modes test this distinction with `twoVariableGoal`.

## stacked_borrows/wf.v, log_rel_structural.v and behavior.v

* Wf lines 8–101 reject literal pointers and call IDs in values.
  The generic expression predicate still leaves head restrictions
  to its parameter. Case branches retain the mapped list of
  propositions. As in SimuLang, `Forall` uses universal quantification
  over members. Both fill proofs induct on the context and split its
  head. A test selects the middle branch under a fork.
* LogRelStructural lines 16–113 keep the source head premise and
  source-to-target head equality. The generic theorems are qualified
  by `LogRelStructural` to distinguish the three identically named
  corollaries in refl.v (exception 2 for namespace resolution).
  Expression reflexivity uses `expr_ind`, packages branch hypotheses
  under a separating conjunction and uses `bigSepL2_forall` with
  `bigSepL_lookup`. Both context proofs use reverse induction,
  the snoc lemma and reflexivity on unaffected expressions.
  `sim_refl` specializes reflexivity at the zipped maps, rewrites
  both projections, then weakens the substitution relation.
* Behavior lines 8–57 use the fixed initial state on both sides.
  Scalar observations ignore pointer details and allow any target
  for source poison. Distinct call IDs remain observable. `ObsResult`
  takes two `borLang.val` arguments as at line 23. Places match any
  place, values use `List.Forall₂`, and the entry argument
  is a singleton poison value. The test instantiates `CtxRef` with
  an empty context and empty program, and checks poison asymmetry.

## stacked_borrows/refl.v and adequacy.v

* Refl lines 8–139 use the singleton map for a function argument,
  binder deletion and reinsertion for a let, and the right operand
  before the left at calls. The proof mode now simplifies substitution
  by a known named or anonymous binder and leaves an unknown one for
  `subst'_substMap`. This is the distinction needed at lines 51–55.
  The scalar and result discrimination tactics retain the public token
  for a pointer or call ID. Lean discharges an introduced side condition
  automatically when the proof is in the local context (exception 2).
* Lines 141–244 and 245–460. Equality on dangling pointers may go
  either way. `sim_eq_op` uses source safety for progress and inverts
  **every** target step. All four combinations of the initial witness
  and the actual answer are present. Both directions of heap-domain
  transfer and both inequality lemmas are direct dependencies.
  `comparePointers` instantiates this with two untagged pointers and
  no allocation premise. Projection uses the paired length and lookup.
  Both case and while use the local `sim_case` with a lookup into the
  paired branches. While uses the empty invariant, exit through
  `liftPost` and the recursive alternative after the body.
* Lines 461–549. `sb_logRelStructural` splits source and target,
  eliminates the impossible literal place and uses the 19 corresponding
  compatibility lemmas. The specialized reflexivity and both context
  rules apply the generic results. Closed simulation weakens the post
  of `genLogRel_closed_1`.
* Adequacy lines 8–64. Scalar observation extracts the call ID
  equality. Value observation inducts on the target list and splits
  the paired separating conjunction. `progRel_adequacy` applies
  `slsls_adequacy` at `isat`, transports the premise with `sat_mono`,
  runs `sbor_init` and supplies the two program fragments before
  choosing the simulation instance. `logRel_adequacy` uses
  `progRel_refl_insert`, `logRel_func` and `logRel_ctx` for the
  edited body and `logRel_refl` for the other entries. The test
  instantiates `sborSig` for a source poison refined to an integer
  and for a well-formed expression in any admissible caller.

## stacked_borrows/examples

* Lib lines 5–66. `newPlace` allocates, writes and returns the place.
  It is an `abbrev` (exception 2) because proof-mode unification at
  opt1.v:59–67 must see the let after substitution. `retagPlace`
  evaluates the place once and replaces the stored pointer.
  `sim_new_place_local` binds allocation, derives the source length
  by the weak write rule, then performs the two local writes.
  `newPlace_safe_reach` uses the allocation step, the pure let step
  and write safety. Tests extract the length and rule out a place
  initializer. Pure lines 7–16 use the pure reductions followed by
  result equality at an arbitrary thread.
* Opt1 lines 12–198. Both proofs use the above reach and simulation
  lemmas before default retagging and a paired unprotected write.
  `sim_opt1` returns 42 against either the original read or poison.
  `sim_opt1'` moves the read, uses `target_copy_deferred` and
  resolves the obligation in the source after the call. Only the
  primed version has an upstream context theorem. The test derives
  the constant variant separately through `logRel_adequacy`.
  Nested lets in the examples need propositional reasoning after
  membership simplification at proofmode.v:617–628. The Lean tactic
  uses `grind only` for the remaining logic. The tactic computes
  through the place helpers. Exposing `ofResult` at `sim_call`
  implements Rocq conversion (exception 2).
* Opt1_down lines 12–128. Moving the read after the call requires a
  function-entry retag. The protected target read uses the call map.
  The proof frees the local variable, removes protection over the
  range, deletes the empty entry, ends the call and handles poison
  via `bigSepL2_forall`. Opt2 and opt2_down pass the shared pointer
  to the unknown function. The shared read moves earlier with a
  protector or, in the primed variant, by deferring the read.
  It moves later with a protector. The default and function-entry
  variants have distinct source expressions.
* Opt3 and opt3_down both start from a write of 42, a call, and a
  write of 13. Each uses the two protected write rules and returns
  the related call results. The target's single write occurs before
  the call in Opt3 and after it in Opt3Down. The downstream tests
  apply the context theorems at `main` with argument `i`.
* Coinductive lines 31–241. Five source projections recover the
  reference, two environments and two function pointers. The length
  proof rules out each short target list. One target copy precedes
  `sim_while_while`. Its seven-part invariant carries both local
  arrays, the local token, the deferred read, both public arrays
  and the public token. Persistence of `deferredRead` is inferred
  locally by unfolding it and `tagTaintedFor` (exception 2 for
  instance search). Each iteration resolves the read before the
  condition call. The proof constrains the case index to 0 or 1,
  frees on exit, and restores the invariant after the second call.
  `loopMain` tests the contextual result at argument `p`.

## tree_borrows/locations.v and tree.v

* Locations lines 13–53 reuse the same block and offset representations
  as Stacked Borrows. `Loc'` gives the offset a parsing name. `Range'`
  pairs a signed offset with a natural length, and `Range` adds a block.
  The separate scoped instances and shift laws keep the source order.
* Tree lines 13–172. `Tree.branch` holds a label, the next sibling and
  the first child. `TBranch` is left nested, as confirmed by printing
  `tbranch` in Rocq. Node folds specialize subtree folds. Mapping
  uses that fold, and joining inspects the label, sibling and child
  in order. The decision procedures use structural recursion on
  those same subtrees. Insertion adds a child at every match.
  The client checks multiple matches and distinguishes a sibling,
  an immediate child and a grandchild. It also checks the order of
  `foldImmediateChildrenAt` across both subtrees.

## tree_borrows/lang_base.v, notation.v and expr_semantics.v

* LangBase lines 33–278 use natural tags, distinguish conflicted
  and activable reservations, and keep initialization separate
  from permission. The seven countability instances keep the source
  injections and inverses. A missing offset defaults to a lazy entry with
  the item's initial permission. The source spelling `immediaity`
  is an alias for `Immediacy`. Lines 281–443 carry sizes in places
  and interior mutability in retags. As in Stacked Borrows, mutual
  structural recursion on expressions and branch lists implements
  `is_closed`, with `isClosedList_eq_all` proving the list equation.
* **Lean idiom (2), LangBase lines 46–77,92–110,122–147,243–278.**
  `AccessRead` maps to `true` and `AccessWrite` to `false` in both
  libraries. In the Simuliris scope their codes are 1 and 2, as at
  stdpp/countable.v:147–150. The same scoped instance is used for
  interior mutability, reservation conflicts and protector strength.
  [End-call folding](#tree_borrowsbor_semanticsv) uses `Stdpp.FoldCode`
  with the same Boolean and integer encoders.
* Notation lines 4–94 use `tb(...)` and `tbr(...)` for the two Lean
  syntax categories (exception 2, as for Stacked Borrows). The size
  in `*{n} x` is a Lean term. Chained stores at line 59 follow
  Stacked Borrows. Reversed branches for `if:`, result
  syntax denoting expressions, and both success and rejection by
  closure search have client checks.
* ExprSemantics lines 10–400 preserve the additional retag argument
  in substitution, both kinds of context, and all three head splits.
  The pointer comparison rules still permit either outcome at distinct
  addresses when one is absent. Lines 402–533 read the tail before
  the current scalar, prove freshness also for the image of the domain,
  and separate pure steps from memory events. A copy needs a successful
  read. The failed-copy constructor at lines 491–495 is commented out.
  The allocation step at lines 504–509 expands the local block name
  in its indices, as in Stacked Borrows (exception 2). The test
  applies the constructor to the type with the original binding.
  Free requires positive size and the exact signed range. Tests invert
  the step to establish both restrictions.

## tree_borrows/tree_lemmas.v

* Lines 7–117. The four forms of `option step in h as x : C` accept
  an equality in either direction or a successful option. They name
  the input equation and leave the residual computation in `h`.
  Use these forms at the calls to `option step`. The ordinary
  stdpp `bind_Some` eliminations instead use
  `Option.bind_eq_some_iff`, with `Option.isSome_iff_exists`
  where the result was existential.
  The tests recover both intermediate values of a nested bind.
  Joining after mapping uses the two composition laws, the delay
  equation and the join/map interchange. The client applies
  `@mapNodes_compose` at three different types in domain,
  intermediate and codomain order.
* Lines 118–413. Separate inductions characterize success and failure,
  subtree and node quantifiers, insertion and transitivity. The
  branch equations in Lean expose definitional reductions to `rw`
  (exception 2). `insert_never_unchanged` retains the unused predicate
  printed by Rocq. The strict-child lemma at lines 400–406 is commented
  out. Lines 414–544 split successful joins in label, sibling and child
  order. The preservation lemmas use `destruct_joined`. The final
  count is the length of the list of per-match child folds.

## tree_borrows/bor_semantics.v

* Lines 28–222. Range application updates the head before the tail.
  Its specification inducts on size and separates the current address
  from all others. `Option.get` on the success proof implements
  `is_Some_proj` (exception 2). The total specification goes through
  `is_Some_proj_extract` and the partial one. The client checks
  exclusion of the upper endpoint.
* Lines 223–577. `StrictParentChildIn` is universal even with missing
  tags. `rel_dec_flip` gives all four symmetry rules. The protector
  decision comes from the witness equivalence. `applyAccessPermInner`
  handles the permission transition before `applyAccessPerm` updates
  initialization and validates the protector. `nonchildrenOnly` tests
  for a foreign parent from the access tag's perspective. Deallocation
  checks for an active strong protector with a pending end action
  after the write.
* Lines 578–738. The table `Reach` and inductive `WitnessReach` remain
  separate. `reach_complete` uses the three inversion tactics on all
  permission pairs. `reach_sound` constructs paths via conflicted
  reservation, active, frozen and disabled in that order. Transitivity
  transports to the inductive relation. Idempotence retains the nested
  witness and protector condition and splits on access, position,
  protector, initialization and permission before the second protector.
* Lines 740–888. Rocq `Check @trees_unique` and `Check @create_child`
  confirm the unused item and call set. At call exit, the protected
  tag and location map pairs are collected first, then the map and
  set folds sequence fallible accesses, hiding the access from children.
  The outer block fold still ranges over the original domain.
* Exception 2 at lines 72–76 and 853–888. Iris-Lean uses ordered maps
  instead of stdpp positive tries. `Std/FiniteMapFold.lean` proves
  the two induction rules via duplicate-free lists. For the order of
  effects, `Std/FoldOrder.lean` implements the codes from stdpp
  `countable.v`, `fin_maps.v:map_countable` and `list_misc.v` using
  Iris-Lean's matching `Pos.flatten`. `Traversal` records the order of
  consing entries in `gmap.v:261–277`, also used by `mapset.v:35–36`.
  `fold_node` gives the recurrence for a right fold at any trie path,
  including the reversal of the path before decoding the key.
  The codes must be injective, as they are for every stdpp countable
  type. The pair instance uses both projections of `prod_encode`. For
  nested maps, equality of codes gives equal ordered entry lists, hence
  pointwise equal lookups. `enumerate_traversal` proves existence by
  inserting each fresh code into a traversal. `enumerate_eq_of_traversal`
  proves uniqueness for any permutation of the entries. These give
  `map_entries_traversal`, `set_entries_traversal`,
  `mapFold_eq_of_traversal` and `setFold_eq_of_traversal` for
  arbitrary accumulators. In particular,
  `endCallOrder` checks the nested tag and location-map instance with a
  fallible tree operation. No commutation premise is needed.
  The test's two `#guard`
  checks compare evaluation with Rocq `Eval vm_compute` on
  `map_to_list` and `elements` for the indicated inputs. To compute
  through the opaque `access_kind_countable`, repeat that instance
  locally under a fresh name ending its proof with `Defined`. The
  tests exercise evaluation only. The ordering proof is independent.
* Lines 890–1049. The ten single-event constructors include separate
  zero copies and writes, insert-then-read retagging and the identity
  retag premise. Failed copy is commented out. Lean indexes the
  initial state of `BorSteps` because the recursive tail starts in
  another state (exception 2). All sixteen local position examples
  on the three insertions close by reflexivity. The external client
  sequences both zero-length events on an empty map.

## tree_borrows/bor_lemmas.v

* Lines 11–312 relate counting and existence by separate tree
  inductions. `unique_lookup` uses `absent_determined` away from
  the match. The reverse immediate-parent insertion argument
  includes the inner induction on the sibling chain. Lines 313–855
  project a successful join with `destruct_joined`, distinguishing
  node and sibling preservation. Transitivity finds the middle
  tag in the child tree then recurses again. The inserted count
  adds the count of matching parents. For `inserted_not_strict_parent`
  take an inserted subtree and use its empty children to rule out
  a strict child. The two candidate creation properties at lines
  730–741 are commented out.
* Lines 856–1529. `unique_only_one_subtree` compares all nine pairs
  of positions. The local positive count proof uses
  `contains_of_tagged_subtree`, which packages the repeated
  `exists_subtree_increasing` and `exists_node_iff_exists_root`
  argument. Both strict and immediate focus equivalences feed the
  cousin tests. The ancestor proof excludes both directions of
  ancestry before the three-way search. A shared strict descendant
  would give two positive counts at the separating branch.
* Lines 1530–1965 keep the distinct sibling and non-sibling counts,
  the proof of nontransitivity by decomposition, and the immediate
  witness in `immediate_sandwich`. The two directions of
  `every_child_ParentChildIn` use separate inductions, splitting
  the parent count and then locating each child. As in TreeLemmas,
  named branch reductions are definitional equations for rewriting.
* Lines 1966–2161 search the root then sibling and child for the
  highest witness. Cross-branch cases use uniqueness. The two
  implicit names of `unique_implies_lookup` are reversed at the
  pin, so `tr` is the tag and `tg` the tree. The last proof rewrites
  all four ancestry tests via `if_same_guard_equal`. Tests extract
  an immediate child with unique lookup, rule out cousins with a
  common child and specialize a child property at two lookups.

## tree_borrows/parallel_subst.v, lang.v and tactics.v

* ParallelSubst lines 9–273 repeat the Stacked Borrows proof
  structure with the six-argument retag. The induction motive
  includes all branch expressions. The tests cover shadowing in
  case branches and both operands of a retag.
* Lang lines 13–297. The state has an allocation-tree map and a
  natural next tag. Retag kinds use the two Boolean cases.
  Expression equality compares the interior-mutability flag as
  well as size. `EncExprLeaf` has ten constructors. The left
  inverse uses the same nested sums, and retag code 15 carries
  four leaves before its two subtrees. Lines 298–556 retain the
  OFE index, the context and classification inversions, and the
  shared event in `BaseStep.headImpure`. An external caller
  constructs both a zero-length copy and a one-location copy.
* Tactics lines 8–73. Qq search and inversion use the Stacked
  Borrows tactic translation (exception 2). Retag search passes
  the extra flag through both contexts. The two sizes are independent
  in the left context (correction 1, as in Stacked Borrows). The right
  context remains available on backtracking.

## tree_borrows/defs.v and steps_foreach.v

* Defs lines 7–132. Rocq `Print item_wf` confirms that a present
  protector excludes ReservedIM, opposite to the comment at line
  22. `Print wf_scalar` gives a signed bound because of the open
  integer scope. The tests check this at a negative bound.
  `Print active_or_prot_init` puts the initialization requirement
  on the second disjunct only. `StateWf` keeps all nine fields,
  including equality with the block projection of the heap domain.
  Tag kinds distinguish reserved and activated unique tags.
* StepsForeach lines 3–185. Both memory folds use natural sequences
  from the starting offset. `apply_within_trees_lookup` recovers
  both trees, the function result and unchanged lookups elsewhere.
  The Stacked Borrows `for_each_lookup` is in a comment at lines
  60–68. The free-domain inversion goes through the two lookup
  cases. Lines 187–238 classify allocation at a fresh block by
  block equality and the two signed bounds. Tests recover the
  bounds and poison value from a successful fresh lookup.

## tree_borrows/steps_preserve.v and steps_wf.v

* StepsPreserve lines 16–195. Both metadata lemmas preserve the tag,
  protector and default permission. The relation equivalences precede
  tag preservation and the per-node specification. Its result gives a
  concrete item update and universal determination of that item. Lines
  196–end lift the permission table cases through the same item update
  and offset split. In the client, initialization on a path is paired
  with the existence and determination of the post item.
* StepsWf lines 9–26. The general first-key laws in
  `Std/MapFirstKey` prove the insertion equation for every accumulator.
  They use the strict order of a trie traversal and induction over
  the enumeration, matching stdpp's first-key induction. The Lean tactic
  `map_fold_weak_ind M as k v m hn firstKey ih in xs` selects a fold
  in the goal before reverting the named variables, then abstracts
  the fold and map together. Lean needs a universe even when the proof
  leaves the first-key equation unused (exception 2). The tactic takes
  it from the first remaining fold over the same map, falling back
  to the primary fold. Use `map_fold_ind_strong.{w}` directly to choose
  a different universe. In the StepsWf tests, `foldOrder` changes the
  initial accumulator and `foldTwoUniverses` rewrites a generalized
  hypothesis with a second accumulator in an arbitrary universe.
  The latter supplies both the map order and the traversal code
  using the key's positive encoding.
* Lines 27–679. The element and forest bounds are implications
  parameterized by the two inequalities in the Rocq Proper instances.
  At lines 255–301, both `tree_items_compat_next_not_containing`
  and the new-tag premise of `apply_within_trees_compat_both` compare
  the integer images of the two tags. The protected ReservedIM case
  uses a fresh offset outside the old map. `Std/InfiniteInt` uses
  the integer maximum from stdpp. The
  allocation proof at lines 680–879 establishes root agreement for both
  the inserted block and unchanged blocks.
* Lines 881–1665. The three parent proofs share `memory_access_every_child`
  to extract both determined items and transfer ancestry.
  `itemApplyAccess_spec` splits both maps at the same offset.
  `applyAccessPerm_eq_some_iff` characterizes the two binds and the
  check on a protected initialized result. The active-cousin proof
  retains both directions of the ancestry test
  and the read and write cases. The deallocation lemmas use the
  successful identity check on the second join. Lines 1666–2083
  preserve the exact block domain for deallocation, keep separate
  zero-size cases for reads and writes, and exclude existing
  protectors for a new call ID.
* Lines 2085–2712. The two families of induction helpers retain
  the inner map and outer list folds. The first-key equation in
  `tree_access_many_protected_not_disabled_helper_2` recovers
  initialization for the full inserted map. The pointwise proofs
  use set-fold induction with unchanged lookups outside the processed
  set. End call obtains each pre-tree via the backwards lemma, then
  uses the individual preservation results and shrinking laws.
  The test applies the backwards lemma to the call set and forest
  before the call ID and resulting forest. It also checks the order
  of both trees before the access kind in `@memory_access_wf`.
* Lines 2714–end. Each insertion proof handles the fresh tag at the
  parent and child separately before using old determination and
  ancestry for surviving nodes. `retag_step_wf` invokes the insertion
  theorem and the read theorem on the intermediate forest. Inspection
  of the Lean proof terms confirms those two dependencies and all
  seven event lemmas in `base_step_wf`. The remaining silent event
  cannot have a memory expression step. The final identity lemma
  handles a zero-sized access even on an arbitrary tree.

## tree_borrows/steps_progress.v and steps_inv.v

* Progress lines 7–180 pair the access success and failure tests with
  join and range induction. `itemApplyAccess_isSome_iff` reduces node
  success to per-offset success. Compatibility then gives the new
  permission by `applyAccessPerm_eq_some_iff`. Lines 181–325 keep
  the domain condition on positive
  deallocation, tail-first heap reads, both directions of the value
  characterization and the unchanged forest proof on zero-sized
  copies and writes. Ending a call requires the protected read result.
* The seven inversions use the matching expression and borrow rules.
  In `head_copy_inv` the failed-copy alternative is commented out at the
  pin. The client extracts the zero-size result and the new write
  forest, and composes allocation progress with preservation.

## tree_borrows/class_instances.v

* The same result coercions and inversion equations as in Stacked
  Borrows apply to steps_inv line 4, class_instances line 19,
  examples/lib line 35 and step_laws/steps_read_write_simple line 86
  (exception 2, tactics lines 49–67). The test `copyResult` applies
  `sim_copy_public` to two explicit places.
* As in Stacked Borrows, purity and safety are separate. For
  `pure_proj` and `pure_case` at lines 47–65, the lookup premise
  determines the output after synthesis. Only these two instances
  disable `synthInstance.checkSynthOrder` locally (exception 2).
  The tests synthesize both and check that `pure_while` needs
  explicit application.
* The proof tactic at lines 115–125 uses reflexive pool reachability,
  the sub-redex argument and `prim_base_step` before inversion. Unifying
  the nested equalities first lets the depth-20 search find the two
  forests of an effective retag. The no-op case retains the test on
  `retagPerm`. Call exit inverts the protected read as well as the ID.
* Lines 187–283. The weak write and retag facts use
  `safe_implies_weaken`, the result variant uses inversion. The test
  synthesizes facts before comparing them to the expected type,
  including allocation, write and retag. At lines 253–258 the
  default fact for allocation is `sz > 0`. The stronger rule at
  cost 2 also supplies a tree lookup. It is available on request,
  as in `examples/lib.v:72`. The test checks both choices and
  extracts both stages of an effective retag under a source context.

## tree_borrows/tkmap_view.v

* Lines 12–93 add the third sum for the two exclusive activation
  states. The inverse of validity and the inclusion proof descend
  through that sum. The public branch is still the only duplicable
  kind. As for the Stacked Borrows view, `tagKindO` is general.
  **Exception 4** at lines 19–486 restricts the algebra to `Nat`
  because Iris-Lean's Csum, Excl, Agree, Heap and View fix their step
  index. The same Proper and Params translation (exception 2) applies
  here, including the scoped synthesis-order setting on `IsOp`.
* Lines 96–486 translate countability to the same comparison laws as
  [the Stacked Borrows view](#stacked_borrowstkmap_viewv) (exception 2).
  `SimulirisTest/TreeBorrows/TkmapView.lean` checks the allocation rule
  with the key evidence and value OFE supplied in source order.
  Lines 96, 104, 162, 194–218 and 485 use the same local fragment
  algebra and relation instances and the same public view instances
  as Stacked Borrows. The client checks which instances it can
  synthesize.
* Lines 96–451 retain the raw view relation, inclusion and agreement
  arguments, the singleton and bulk rules, and exclusion of conflicting
  frames. The update requires a non-public old kind and accepts an
  arbitrary new kind. The commented-out make-public lemma contributes
  no declaration.
* Lines 572–837 retain separate sealed authority and elements. Each
  of the two updates unseals and applies the view update directly.
  As for Stacked Borrows the unsealing equations take the type and
  instance parameters before comparing the functions.
  The client inserts a reservation, activates it and uses
  `tkmap_update_strong` to publish it as at step_laws/steps_opt.v:50,
  then splits the public element.

## tree_borrows/trees_equal/disabled_in_practice.v and trees_equal_base.v

* The disabled witness can be the node itself or any ancestor.
  The protected active cousin case excludes both Cell and ReservedIM.
  The client checks that the lazy Cell case cannot be disabled this way.
  At line 52, `Set Printing All. Print disabled_tag.` shows
  `Z.lt (Z.of_nat tg) nxtp`. The threshold in `DisabledTag` and the
  corresponding preservation lemmas is an arbitrary integer. At uses
  with a natural next-tag counter the comparison reduces by
  `Int.ofNat_lt`. The test also covers negative thresholds.
* Base lines 13–160 retain the two directions, all seven permission
  rules, per-offset equality and the three clauses of `TreeEqual`.
  `Option.Rel` supplies the two matching constructors of stdpp's
  option_Forall2 (exception 2). Lines 161–400 use determination in
  reflexivity, reverse the direction on symmetry and lift through a
  block via inversion on both lookups. The client matches a change
  at one block, then reverses the result.
* The three asymmetric preconditions at lines 412–454 compare each
  tag to the access tag in that order. The protected read's mode test
  stays under the per-item quantifier. Its false branch includes the
  Frozen test on the accessed item.

## tree_borrows/logical_state.v

* Lines 14–126 retain the five entries of the resource signature.
  Each heap view maps a tag and block to an integer-indexed heaplet.
  The logical protector order distinguishes both access modes.
  Lines 129–310 use forward equality from source to target with
  source call IDs. The location alternatives retain the active
  unique tag and ensuring protector conditions. `GMap.dom_insert_lookup`
  supplies the stdpp domain law for both private updates.
* Lines 313–604 parameterize the call interpretation by its
  no-children predicate. Deallocable protection quantifies over all
  matching items, ensuring protection requires a witness. The
  ownership conditions keep the conditional Frozen test and the
  separate cases for immediate children, parents and cousins.
  `TagInterp` requires nonempty local heaplets, two directions of
  domain agreement and one block per tag on each side.
* Lines 605–849. Public calls use the dead-or-empty alternative.
  The persistent tainted element carries a source `DisabledTag`
  through the interpretation. `borInterpInner` supplies `TagIsUnq`
  to the call interpretation. The pure projection uses both
  `stateRel_get_pure` and `stateRel_dom_eq`.
* Lines 851–1250. Each array assertion is a single ghost element.
  In the strict read lemma, the premise already gives the physical
  values at the read offsets. The length equation lets Lean apply
  `readMem_values'` directly. For a read from a larger heaplet,
  use the lookup bounds to translate each offset once. The last bound of
  `write_range_to_list_is_Some` at 1075 adds the integer base offset
  and the integer length. The witness used to index the list remains
  a natural. Both write proofs use induction on
  the values and commute the earlier insert out of the recursive
  memory write. The two list lookup lemmas retain the old length
  bound, including when an out-of-range set does nothing. The ghost
  update keeps the length premise even though the update rule can
  be applied without it.
* Lines 1252–1556. Scalar inversion uses wands where the pin uses
  wands. Pointer equality carries the public tag and any target may
  refine source poison. The two lookup premises at 1384–1406
  compare the integer images of the index and length, as in
  Stacked Borrows. `willReadInSimulation` takes the source first
  but passes the target first to `valueRel`. The commented poison
  alternative is absent. The signature, program and tag notations
  follow the Stacked Borrows encodings. Proof-term inspection of
  `sbor_init` finds ghost-map and tag-map allocation, program
  initialization, `trees_equal_empty`, `wf_init_state`, distribution
  of the function facts and program agreement.

## tree_borrows/trees_equal/random_lemmas.v and inv_accessors.v

* The 31 lookup and ancestry results include both transfers across
  tree equality, antisymmetry at This and the protected-offset test.
  The second transfer uses symmetry. Repeated names use the
  `RandomLemmas` namespace (exception 2) to distinguish earlier
  declarations such as `tree_lookup_unique`.
* Accessors lines 15–158 retain the domain and fresh-block facts,
  both directions of lookup under extension and the allocation
  update. `InvAccessors.freeMem_dom` follows the Stacked Borrows
  module qualification. The pin comments out the later allocation
  update for the interpretation, the write and retag arguments
  and old stack-specific material. The 27 live declarations
  include the separate deallocation update.
* The local shape proofs extract a first offset from a nonempty
  heaplet and use tag uniqueness to exclude children. Each local
  read invokes the corresponding shape proof. Protected reads
  keep a single item across offsets. The source side transfers
  protection through tree equality, using the Cell and disabled
  cases. Both protected reads and both post-access proofs use
  `read_own_on` to recover ownership from the lookup at each offset.
  For post-access reads `read_after_access` obtains the precondition
  from the successful node action. Both statements retain the
  nonempty premise from Rocq, marked `_hn` because the argument
  also works for an empty read.

## tree_borrows/tree_access_laws.v and tag_protected_laws.v

* Tree access lines 18–431 derive both directions on maps, separating
  in-range accesses from other offsets and blocks. In the combined
  rule at lines 73–76, the two permission lookups are local to each
  offset. The separate rules specialize the combined rule on the
  affected block. A different block retains its original lookup.
  Reverse lookup pulls the tag back by preservation of tag counts,
  then uses the forward rule and uniqueness.
  The four single-tree proofs use singleton maps. Lines 432–509
  split the no-op and effect cases. `applyAccessPerm_eq_some_iff`
  supplies the transition and initialization facts.
* Lines 510–771. The private-location proof uses the local singleton
  or the active protected node. In the latter case, a strict child
  would have to access a disabled immediate child. The proof term
  uses `callSetInterp_access`, `apply_trees_access_lookup_general`
  and `immediate_sandwich`. The earlier-access proof compares the
  two positions by child versus foreign, using preservation and
  minimality of inserted ancestry. The local identity proof uses
  the root invariant at each offset.
* Protector lines 13–245. Initialization is conditional on the
  complement of a same-tag in-range access. The ensuring case uses
  forward lookup and the deallocable case reverse lookup. Both use
  `protected_access_in_range`, which applies the shared validation
  and cell-preservation laws.
  Deletion factors out the write and uses the strong-protector scan
  or the supplied exclusion of weak protection. Creation preserves
  the old tag in both lookup directions.
* Lines 246–411 lift via singleton maps, then induct over the map
  of offsets and the list of tags. In each induction, the local
  fold `fn` at lines 283 and 303 is reduced before the success
  equation is introduced. Call removal uses pointwise
  preservation and retains the disjointness clause. The client
  instantiates the post-state at steps_refl_endcall.v:74,147.
  Both law modules publicly import `LogicalState` (exception 2
  at the imports) because its types occur in public signatures.
  Rocq imports the module without re-export. The extra Lean
  visibility does not change any premises.

## tree_borrows/loc_controlled_laws.v and wishlist.v

* Lines 12–355 preserve public and unique control outside the
  access via reverse lookup and local control via forward lookup.
  Self writes use the memory lookup cases. Invalidation of others
  rules out the strict descendant via an immediate child.
  At line 222 Rocq infers `A : Type` (check
  `@loc_controlled_write_invalidates_others`), unlike the explicit
  `A : Prop` at 1348. Exception 2 uses a Lean opaque constant
  proved by false elimination with `A : Sort _` since Lean theorems
  can only conclude propositions. Clients instantiate both
  `False` and `Item`.
* Lines 356–725 retain the unprotected, protected and optional
  protector cases, the reborrow proof by child determination and
  reverse lookup, then old and new lookups and relative positions
  through insertion. The new tag cases distinguish the immediate
  parent, distant ancestors and cousins.
* Lines 726–1440 preserve control through reads and restricted
  writes. `nonchildren_parent_other` factors the parent and cousin
  argument common to public and unique tags.
  `protected_unique_exclusion` shares the two exclusion proofs
  with the disjunction of activation and a write.
* Lines 1441–1870 use the split lookup for the protected access.
  In the child case, `applyAccessPerm_eq_some_iff` gives the inner
  transition directly. This removes the conditional simplification by
  `if_both_sides_same` at line 1508. `applyAccessPerm_cell_iff` shows
  that a validated Cell must already have been Cell.
  The two chains of helper lemmas lift well-formedness and control
  over offsets, tag lists and blocks. The proof before call
  removal uses both chains, `big_ext` and
  `apply_within_trees_foldr`. The generic map fold at 1584 uses
  the ordered-map and fold encoding described above. Exception 2
  at 1613–1619 qualifies `LocControlledLaws.PS` and `setStrs`
  since the section-local names occur in public statements.
* Lines 1871–2354 establish allocation and sufficient conditions
  for access. Both enabling proofs use `apply_access_success_condition`,
  `mem_apply_range'_success_condition`, `immediate_sandwich` and
  mutual ancestry. The remaining results supply the asymmetric
  access premises and exclude ReservedIM and active children.
  Clients derive copy and write steps as in steps_prot.v:49–54,
  211–223. The nonempty read and explicit write lookup are distinct.
* Exception 2 at imports 9–10 makes LogicalState and TreesEqualBase
  public for their types in signatures. Wishlist has only exports.
  Its client uses all three sets of laws in an end-call argument
  with no other import.

## tree_borrows/trees_equal/trees_equal_initcall.v and step_laws/steps_refl.v

* Initcall lines 16–186. Monotonicity of activity and the fresh
  upper bound for inactive protectors give both directions of
  the one-sided simulation step. Lift the seven permission cases
  through locations, items, trees and maps. The client reorders
  the union as at the use in `borInterp_init_call`.
* Steps lines 23–174 retain the positive-size consequence of
  source safety, target inversion, public tag insertion, source
  step by determinacy of the fresh block and re-establishment of
  each interpretation. The domain and fresh poison cases use
  `initMem_dom` and the fresh lookup inversion. The final two pure
  arguments are factored as `alloc_call_interp` and
  `alloc_tag_interp`. The new public tag has no heaplets.
* Lines 178–326. Fresh call insertion uses `disabled_tag_mono`
  and `trees_equal_mono`, the two active-call arguments share
  `init_call_control` and both final states use
  `initcall_step_wf_inner`. The lifting lemma invokes this
  update. Publication updates the interpretation separately.
  The call rule uses call lifting, the loop uses pure
  coinduction and fork discharges a singleton list relation.
  Clients reproduce the simulations in refl.v:117–125,439–444.
* Exception 2 at imports 9–11 exposes LogicalState in StepsRefl
  and TreesEqualBase in TreesEqualInitcall for Lean public
  signatures. No changes to the proof premises.

## tree_borrows/trees_equal/trees_equal_{more_access,preserved_by_access_base,transitivity}.v

* More access lines 17–216. In the exceptional child write,
  project global success to the protected cousin and derive a
  contradiction. The pseudo-disabled case uses disjoint children
  of cousins and transitivity of ancestry. A frozen witness rejects
  a child write. Lines 217–479 align the relative positions and
  split off the no-op once for the permission cases. The disabled
  ancestor rules out child access. For a protected foreign access
  to a non-Cell item use non-disabling of parents and increasing
  initialization to show laziness. Lines 480–613 lift via the
  offset success test and all lookups to blocks. Tests exercise
  both reads and forward writes as at steps_read_write_simple.v:
  121,240. Reverse reads use symmetry.
* Access base lines 17–202 project successful node updates to
  the relevant offset. The active cousin survives. An in-range
  child access conflicts with either an actual disabled permission
  or a protected active cousin. Uniqueness unifies the witnesses
  when lifting actual disabling. Lines 203–381 distinguish the
  frozen and disabled outcomes including skipped parents, preserve
  Cell in both directions, and lift the ancestor witness and the
  absent-tag case through the block update. The client restores
  the tainted-tag interpretation as at steps_read_write_simple.v:
  154,270. The two final Rocq Definitions are opaque (Qed) proofs
  of propositions, hence Lean theorems.
* Transitivity lines 16–285. Useful protection transfers using
  non-disabling of ancestors and the active-cousin exclusion.
  The decision at 112 is transparent. It searches for a witness using
  the opaque relative-position equality at `lang_base.v:240`. The
  wrapper at 149 ends in `Qed` and stays opaque. The test proves
  the cases with and without an active sibling and for Cell, then
  checks evaluation separately.
  At 161 `Set Printing All` shows Rocq `sum` applied to two
  propositions. Exception 2 uses Lean `PSum`, since `Sum`
  expects types. The opaque result retains two distinguishable
  branches and uses `find_highest_parent_with_property`.
* Lines 286–423 choose the highest disabled witness to transfer
  to every related tree. Frozen transfer allows an active
  counterpart only forwards, or yields a common disabled witness.
  Lines 424–626 compose the seven permission cases. The repeated
  disabled-parent argument factors the initialization and Cell
  observations as `trans_init_cell`. The term uses
  `trees_equal_transfer_disabled_in_practice_twice`,
  `trees_equal_transfer_frozen_in_practice_many` and both pseudo
  transfers. Lift through items and unify the two middle lookups
  before composing the trees. The client composes a target update
  via `apply_within_trees_lift` as at steps_prot.v:62–70.
* Exception 2 at line 11 in each file makes TreesEqualBase public
  because its types occur in public statements.

## tree_borrows/trees_equal/trees_equal_{preserved_by_access,dealloc}.v and step_laws/steps_refl_delete.v

* Preservation lines 18–176 lift the active cousin, frozen and
  disabled witnesses. Initialization changes according to the
  range and the relative position. The child case uses
  `most_init_absorb`, the cousin case uses `most_init_noop` and
  unrestricted access uses commutativity. Lines 177–587 pair the two
  node specifications once and distinguish no change from two
  successful permission applications. `reserved_access` factors
  the repeated machine cases. The pseudo-disabled case excludes
  a child access using the second tree. In `frozen_parent_effect`
  the frozen witness transfers to a frozen or active counterpart,
  or yields a disabled witness. A write disabling the former
  must disable the latter. The backwards case exchanges trees.
  The directional case checks both one-sided possibilities.
* Lines 588–790 use metadata preservation, lift to all lookups,
  specialize the access mode, remove the successful identity
  scan from deallocation and finally use block lookup on the two
  maps. The client combines success and preservation as at
  steps_read_write_simple.v:121–125.
* Dealloc lines 18–157. Compare protector end actions using
  ancestor non-disabling or active-cousin exclusion. Transfer
  write success, re-establish the needed invariants and use
  equality after the write. A strong active target protector
  with an end action would have failed the source scan.
  The client lifts the deallocation argument to tree maps.
* Public free lines 22–144. The proof uses
  `tree_equal_allows_more_deallocation` then
  `tree_equal_memory_deallocate`, inverts the target step and
  matches the source. The call component in `free_call_interp`
  rules out a surviving weakly protected unique location via
  `protected_active_loc_does_not_survive_write_access`. It derives
  the offset bounds from deallocation and location control.
  Both tag updates use `loc_controlled_dealloc_update`. The client
  binds public allocation to free, consuming the related places
  as at refl.v:455.
* Exception 2 at imports 9–12. TreesEqualBase and LogicalState
  are visible where required by the public signatures.

## tree_borrows/trees_equal/trees_equal_endcall_law{,_2}.v and step_laws/steps_refl_endcall.v

* First law lines 14–403. Keep old and new pseudo-conflict
  and pseudo-disabling witnesses separate through the offset map,
  then combine them through the list of protected tags. Helper
  `active_before_access` isolates the active cousin argument in
  the old-witness proof. The case that creates activity requires
  a child write, so the two cousins have disjoint descendants.
* Lines 404–1105. Preserve protectors, initialization, cell and
  initialized active permissions. Use the same nested inductions
  for each fact. In the empty cases `RandomLemmas.tree_lookup_unique`
  is the statement from random_lemmas.v:326. The single-step
  proofs at 463–596 use `tree_determined_unify` on the two
  determinations. For the scan's idempotence compare memberships
  in both directions through `tree_all_protected_initialized_elem_of`.
  The two possible actions are distinguished by activity at an
  initialized location.
* Lines 1106–1374. Remove the call after accessing both trees.
  `remove_conflict_witness`, `remove_disabled_witness` and
  `remove_disabled_parent` share the two copies of each case.
  A protected cousin for the ending call is in the scan,
  so its effect is already real. Apply this again to tainted
  tags. In `disabled_tag_at_remove_call` recover the explicit
  permission at the offset using `mem_enumerate_sat_elem_of`.
  At 841–852 the induction only needs the intermediate lookup
  of the tag under consideration. For set membership at 1059–1065
  and call removal at 1133–1144, derive well-formedness of the
  updated trees. The additional preservation theorems remain
  available separately.
* Second law lines 17–189. Compare the scans on distinct
  related trees. Exclude an initialized protected non-cell
  below a disabled parent, then compare cell and active
  permissions. Lines 190–409 use non-children-only success
  and preservation on the identical schedule. The map proof
  uses the same first key on both sides. The tree-map proof
  uses pointwise existence followed by pointwise equality.
  Irreversibility for a disabled tag follows the three folds.
* The clients exercise removal in isolation and after the
  access proof. Both simulations (lines 22–170) invert the
  target step, delete the empty ghost call entry and update
  tainted tags via access then removal. `endCall_stateRel`
  and `endCall_tagInterp` factor the repeated state and tag
  arguments. The public rule gets ownership from
  `pubCid_endCall`. The owned rule receives it directly.
  Both are tested under a bind from InitCall as used separately
  at refl.v:136 and examples/protected/mutable_reorder_read_down.v:110.
* Exception 2 at imports 9–11. TreesEqualBase and LogicalState
  are public where exposed in theorem types. At steps_refl_endcall.v:124–135
  the public rule uses the interpretation returned by `pubCid_endCall`.
  Unfolding `pubCidInterp` and `callIdIsPublic` exposes the unchanged
  call data under the updated tree fields.

## tree_borrows/early_proofmode.v and step_laws/steps_read_write_simple.v

* EarlyProofmode lines 15–26 place the three result rules before
  the tactics. The first two construct the witnesses for the
  lifted postcondition, the third uses `liftPost_val`.
  After line 26 the Rocq file matches stacked_borrows/proofmode.v
  apart from a comment. The 25 remaining rules, 24 named Ltac
  helpers and tactic forms use the same translation, with natural
  sizes in place expressions. Line 576 shares the
  [`discr_source` correction (1)](#stacked_borrowsproofmodev).
  The same exception 2 applies to
  environment interpretation and tactic syntax. Line 636 uses
  the same binder order as Stacked Borrows line 623. Both
  tactics reduce transparent helpers inside expressions and case
  branches before substitution. The closure proof uses the two cases
  of `freeVars_result` (parallel_subst.v:203–205). At
  examples/protected/shared_insert_read_coinductive.v:103–106, splitting
  the source result lets the proof compute the substitution on a place
  or a value. The other protected clients can still rewrite
  `subst_result` under `source_bind`.
  Imports of the language tactics and instances are
  public to support the exported scoped commands. Tests include
  `log_rel`, a failing projection side condition, places, arbitrary
  results and `sim_apply` on an owned EndCall.
* Simple steps lines 22–85 bypass tree access at zero size.
  Invert target steps and construct source steps directly.
  Source write uses `safe_implies_write_weak` for the empty
  list. These four rules are exercised by the two-sided rules
  via `target_apply` and `source_apply`.
* Lines 86–210. Match a successful read using more-access,
  preservation and the domain equality. An accessed private
  location would contradict `protected_priv_loc_does_not_survive_access`.
  Use public lookup and the two read specifications pointwise.
  The failed-copy case in the source is commented out.
* Lines 211–333. Compare the two writes at and outside the
  addresses written. Use public invalidation at the writing
  tag, invalidation of other tags elsewhere in the range,
  and the outside-access lemma beyond it. The two copies of this
  proof share `public_write_controlled`. In both rules,
  `CallSetInterp.after_access` uses `tag_protected_preserved_by_access`
  and the two well-formedness proofs retain the base steps.
  The clients apply `rrel_place` and discharge the two value
  continuations from refl.v:322–351. Exception 2 at import 9
  exposes LogicalState for the rule signatures.

## tree_borrows/trees_equal/trees_equal_create_child.v and step_laws/steps_retag.v

* Creation lines 17–110 preserve existing lookups, disabled
  witnesses and frozen witnesses. At 58 and 72 the Rocq Definitions
  ending in Qed have proof types and translate to opaque theorems
  (exception 2). Lines 111–161 recover both forms of ancestry
  from the relative position, including the vacuous predicates
  when a tag is absent.
* Lines 162–390. Compare old and new tags separately for parent,
  immediate parent and cousin relationships. Transport the conflict
  and disabling witnesses, split on all seven permission cases
  and lift to blocks. The private lemmas from `parent_after_insert`
  through `fresh_witness` name these subproofs. The `retagChild`
  test and the next module use the resulting intermediate trees.
* Retags lines 25–65 recover a readable heap via the root and the
  successful permission transition. Lines 67–279, 304–577 and
  578–749 share the same construction. `retag_pair` creates the
  target child, establishes both intermediate states, transfers the
  read and proves preservation. `RetagStep` groups these facts.
  `retag_values` traces the read back to a virtual parent access.
  It opens the state relation at the offset being read, identifies
  the source scalar by the two lookups in the public case and
  excludes a private location with that public tag. Default and
  function-entry retags pass those values to their continuations.
  The public rule needs only the new pointers and skips the heap
  reads. At 249–252, 543–546 and 733–735, `retag_empty_dom`
  uses both heaplet domain inclusions to contradict freshness.
* Match the actual target step by inversion. Preserve disabled tags
  through creation then access. Preserve protection and old controls
  in the same order. The two applications of `loc_controlled_ext`
  at lines 529 and 538 transfer control using the old heap, trees
  and calls. In `RetagStep.control` these three equalities hold by
  reflexivity. Default and function entry insert two heaplets
  and derive control of their contents from reborrowing. At 281–303
  the location map includes exactly the offsets strictly below the
  size. Function entry updates call ownership, checks disjointness,
  finds the newly created item and initializes protection by reading.
  The public rule leaves the two heaplet maps unchanged. As at
  578–582, its input relates tags `ot` and `os` but both retag
  expressions use `ot`. Tests exercise this interface at refl.v:367
  and the singleton function entry at examples/protected/mutable_reorder_read_up.v:74.
* Exception 2 at creation import 11 and retag imports 8–9. Lean
  exports TreesEqualBase, Wishlist and LogicalState respectively
  for public statement types. There are no new hypotheses.

## tree_borrows/step_laws/steps_opt.v

* Lines 24–309. Publishing a unique tag filters weak no-children
  protection to deallocable. Publishing a local tag leaves the
  call map intact. Both update the tag authority and delete the two
  heaplets. For a private location on that tag, recover the unique
  block and index and use the two control proofs, then
  `bigSepL2_lookup_acc`. In the unique case get the preconditions
  from the protecting call and the tree equality witness. The
  local case uses the trivial precondition. `publish_tags` shares
  the domain and control argument with separate same-tag deletion
  lemmas at the two call sites. For other tags at lines 153–162
  use the tree lookup within the updated call and the block-indexed
  lookup in the other calls.
* Lines 310–465. Keep the range premise even though the proof
  uses the protected entry directly. Removing the tag from the
  call set publishes the locations of an active unique tag via
  `protected_tags_bor_state_pre` and `tag_protected_for_trees_equal`.
  The public and reserved instances supply empty arrays and the
  active instance returns both arrays. `publishReserved` composes
  publication with removal as at mutable_reorder_read_up.v:107–109.
  Lines 467–492 match Stacked Borrows, with the same target
  inversion and source construction. Exception 2 at import 9
  exposes LogicalState in Lean as required by these signatures.

## tree_borrows/step_laws/steps_local.v

* Lines 27–103 derive the full heap read and singleton tree shape
  from the array and tag, apply the range bounds at both endpoints,
  then use `local_access_preserves_unchanged`. Target inversion
  includes the zero-sized alternative. The source constructs a step.
* Lines 104–319. The target assumes the write size. The source
  obtains it from `safe_implies_write_weak`. `LocalWrite` names
  their common bounds, write specification, tree and domain facts.
  Keep the target zero case before updating the ghost array.
  For each array update, transport nonemptiness by length, recover
  the old control for offsets in the heaplet by ruling out
  a missing lookup with `list_to_heaplet_lookup_None` and exclude surviving
  controls at other tags by write invalidation. On source writes
  use the old domain agreement to recover target privacy.
* Lines 322–511 allocate a fresh local tag with two nonempty
  poison arrays. Establish the relation by distinguishing fresh
  from existing blocks, preserve old controls and use
  `loc_controlled_alloc_creates_local` in both memories. Lines
  515–651 retain the length premises, transfer the deallocation
  through tree equality, use the one-node tree to exclude
  protected unique tags in the freed block, delete both heaplets
  and keep the tag. `allocateAndFree` passes these resources
  between the two rules used at examples/lib.v:48 and
  examples/protected/mutable_reorder_read_up.v:106. Exception 2
  at import 9 exposes LogicalState for the signatures. Both writes
  keep the call data unchanged. The proofs frame the interpretation
  after unfolding `pubCidInterp` and `callIdIsPublic`.

## tree_borrows/trees_equal/disabled_tag_rejects_read_precisely.v

* Lines 19–114 turn a successful access into a successful
  transition at the witness or its protected active cousin.
  Exclude both using the relative position and the permission
  table. Lift to a disabled parent, a disabled-in-practice
  witness and any disabled tag at a location.
* Lines 116–182 start from the failing node and offset. Use the
  protected-parent property at the node itself. A foreign failure
  requires a protected active item. The parent case yields an
  active child, the cousin case uses the absence of active cousins
  to construct a disabled witness. A child failure identifies
  a disabled permission directly. Keep both interior-mutability
  exclusions. The uses in steps_unique.v:72 and
  steps_source_only.v:54,182 are inside comments. The separate
  `readFailsIff` test combines both directions for a read
  excluding children. Exception 2 at import 11 exposes
  DisabledInPractice in the public interface.

## tree_borrows/step_laws/steps_unique.v

* Lines 28–241 take a successful, nonempty source copy, transfer
  the read to the target and get the per-offset values by the
  two after-access accessors. Use the strict read specification
  to prove the source then target result equalities. Preserve
  both result adapters, including their local size bindings.
  The poison alternatives are commented out at the pin.
  `copyWitness` exercises the conversion used at
  examples/unprotected/shared_delete_read_escaped.v:117.
* Lines 244–561. A zero write updates just the tag. Domain
  uniqueness and the empty heaplets exclude private entries.
  Otherwise transfer the access, update both ghost arrays and
  activate the tag. The update establishes the new control
  directly, so Lean omits the unused pair of old ownership proofs.
  The Boolean still chooses between related new values and a
  call protecting every written location. The former establishes public lookup by index, the
  latter witnesses privacy. `activate_same` derives active
  control, `activate_other` excludes other controls in range
  and uses outside preservation elsewhere. Lines 563–600
  instantiate both branches. `writeDifferent` checks the
  protected application from mutable_reorder_write_up_activated.v:93
  with unequal integers. Exception 2 at import 9 exposes
  LogicalState for the rule signatures.

## tree_borrows/trees_equal/trees_equal_asymmetric_prot.v

* Lines 33–181 and 189–305. Transfer membership and relative
  positions, recover each affected item and inspect the range
  update. Resolve both tag equalities, open the inner permission
  transition and its validation, then split on relative position.
  In both proofs `asymmetric_sandwich` finds the immediate
  child on the way down to a descendant. `asymmetric_disabled`
  supplies witnesses before and after access. The read proof
  handles lazy and initialized disabled permissions inline.
  The write proof supplies `disabled_is_disabled` from lines
  183–187. In the other read mode the frozen witness is chosen
  on the side specified by the direction. Cousins use the
  protected reader for pseudo-conflict or the active writer
  for pseudo-disabling. Ancestors and the accessed item use
  reflexivity. Here and in the source read, `TreeLookup.eq_of_rel_this`
  identifies the accessed item by `rel_this_antisym` and uniqueness.
  `bothDirections` checks the two read directions.
  Exception 2 at import 11 exposes TreesEqualBase for the types.

## tree_borrows/step_laws/steps_prot.v

* Lines 27–181 use the corresponding protected accessors and
  strict read specification, then enable nonempty reads from
  ownership. Target steps require inversion. Source steps are
  supplied. Both proofs lift the previous tree lemma, composing
  on the right for a target step or using symmetry on the left
  for a source step. Only the source step transforms the
  disabled-tag evidence.
* Lines 185–487 first recover the old slice, then show validity
  of the smaller write and enable the write for an active unique
  tag. Repeat the tree argument with the write precondition.
  Update one ghost heaplet. The written range is private by
  protection and, on the source, agreement of heaplet domains.
  `ProtectedWrite.control` inverts the list update at a common
  key and distinguishes overwritten cells from unchanged cells.
  At another key use invalidation or preservation outside the
  range. Apply domain equality to the remaining call and tag
  obligations. The application at mutable_reorder_write_up_activated.v:106
  uses one cell. `sourceMiddle` and `targetMiddle` check that
  protection can cover just the accessed subrange. Exception 2
  at import 9 exposes LogicalState for the public signatures.

## tree_borrows/trees_equal/trees_equal_source_read.v

* Lines 29–131 start from the same tree, without a protector
  premise. Distinguish foreign and child positions. In both
  foreign cases the active permission must be initialized.
  Success excludes a protected active permission. Use the two
  one-sided simulations for freezing and reservation conflict,
  with the new source first in the permission comparison.
  `newBeforeOld` checks the direction needed for transitivity.
  Exception 2 at import 11 exposes TreesEqualBase.

## tree_borrows/step_laws/steps_source_only.v

* Lines 27–149 obtain the successful source access from pool
  safety and exclude zero size. Use the after-access accessor,
  recover the values, enable the read and compose the reversed
  tree relation with the original one. Lines 190–216 specialize
  the result to a previous value relation. The failed-copy branch,
  `source_copy_poison` and the poison continuation are in comments.
  `delayedSourceCopy` checks the two applications at
  shared_delete_read_escaped.v:117–119. Exception 2 at import 9
  exposes LogicalState. Unfold `willReadInSimulation` immediately
  before introducing the persistent relation so Lean can find
  the instance on `valueRel`.

## tree_borrows/steps_all.v, primitive_laws.v and proofmode.v

* The three export lists first gather all ten step modules,
  then add the two generic program and heap interfaces,
  language notation and tactics, then EarlyProofmode.
  The import-only tests use a theorem from each step module,
  a zero-sized source write and a target write under
  `target_apply`. Exception 2 at proofmode.v:3. Lean opens
  `Iris.BI` and the scoped `SimProof` notation in the client.

## tree_borrows/wf.v, log_rel_structural.v and behavior.v

* Wf lines 8–101. Well-formed values exclude pointer and call
  literals. As in Stacked Borrows, expression head restrictions
  are parameters, case branches use the mapped predicates, and
  filling is proved by induction over contexts. Match both
  interior mutability and size in the retag head. The client
  checks a middle arm inside a fork.
* LogRelStructural lines 16–113. Preserve the source head
  hypothesis and head equality. Use expression induction and
  paired list lookup, then reverse induction on evaluation and
  arbitrary contexts. `sim_refl` specializes to the zipped
  substitutions and weakens the relation on them. The generic
  results live under `LogRelStructural` to leave room for the
  concrete corollaries (exception 2). The import of the proof
  mode here and in Refl and Adequacy goes to EarlyProofmode.
* Behavior lines 8–58. Both states must be initial. As at line 24,
  `ObsResult` takes two `borLang.val` arguments. The observation
  relates any two places, compares values pointwise
  and permits any scalar for source poison. The default predicate
  excludes literal places. `contextAtMain` chooses a caller and
  checks the free variable condition on the two filled terms.

## tree_borrows/refl.v and adequacy.v

* Refl lines 8–140. Discharge singleton substitutions for
  functions, reinsert a let binding, simulate the argument before
  the function and use the public call-ID laws. Lines 141–459
  transfer pointer equality in both directions by agreement of
  heap domains and inequality by scalar inversion. Invert the
  target step separately from the safety witness. For retagging,
  retain size, mutability and retag kind in the compatibility
  lemma. The local case rule uses paired branch lookup, also
  in the recursive while proof. The pointer test supplies the
  public tag and assumes no allocation.
* Lines 461–547. `tb_logRelStructural` is the Tree Borrows counterpart
  of Stacked Borrows' `sb_logRelStructural`. Rocq uses the `sb` prefix
  in both modules. Split source and target, eliminate the literal place,
  apply the compatibility lemmas, then specialize reflexivity
  and both context rules. The closed simulation uses
  `genLogRel_closed_1`.
* Adequacy lines 8–64. Extract call-ID equality directly from
  `scRel`. Induct on the target value for paired observations.
  `progRel_adequacy` uses `slsls_adequacy`, `sat_mono`,
  `sbor_init` and `rrel_obs`. `logRel_adequacy` uses
  `isat_intro`, `progRel_refl_insert`, `logRel_func`,
  `logRel_ctx` and `logRel_refl`. Checked these direct
  dependencies in the proof terms. The clients use the
  concrete signature for poison refinement and well-formed
  reflexivity.

## tree_borrows/examples/lib.v

* Lines 7–88. Scalars occupy one slot. Keep both place
  constructors, prove the whole-range update by index and use
  source safety for size before the two local stores. The reach
  proof uses strong allocation safety, constructs the memory
  and borrow steps and binds the let. Weak write safety yields
  the initializer length and the place alternative is impossible.
  Both consequences are checked separately. Exception 2 at lines
  7 and 10. Both `sizeofScalar` and `newPlace` are reducible.
  Iris-Lean's `iapply` must match the size to one in
  `newPlace_safe_reach` (protected/mutable_reorder_read_down.v:56–57).
  Binding the allocation under substitution needs `newPlace` to
  reduce as in the Stacked Borrows examples.

## tree_borrows/examples/protected — read reordering and insertion

* Each module keeps its two expressions, `log_rel` proof and
  contextual corollary. Instantiate `logRel_adequacy` at
  `GFunctors.bundle sborSig`. As in the Stacked Borrows examples,
  Lean's bind and finish tactics handle `simExpr_base` when they
  reach the continuation (exception 2, e.g. lines 52 and 68 of
  mutable_reorder_read_down.v). The proof still obtains size
  information from the source, allocates the local, reads the
  pointer on each side, uses retag safety to identify it, and
  writes the reborrowed pointer back on each side. For the singleton
  stores, `hwrite` expands `writeRange` and checks its bounds. In the
  two coinductive examples it applies `write_range_to_to_list`
  instead, as at shared_insert_read_coinductive.v:158–160,244,251
  and unprotected/shared_delete_read_escaped_coinductive.v:154–156.
* mutable_reorder_read_down.v and mutable_reorder_read_up.v,
  lines 8–124. Use the entry retag of a mutable reference,
  move the two protected reads to opposite sides of the empty
  argument call, free the local and publish the reserved tag
  before removing the protector. The two shared_reorder_read
  files, lines 8–134, pass the reborrowed pointer to the call,
  so use the persistent public tag in the call argument proof
  and retain the two heaplets. Both pairs are tested in both
  directions on definitionally identical terms.
* shared_insert_read.v:14–157. Retain the call result. After the
  target read, invert the source comparison to get an integer,
  use the paired value relation to identify the target integer
  and split on `≤ 0`. Read on the source only on the true branch.
  Each branch disposes of the local and the protector.
* shared_insert_read_coinductive.v:38–278. The programs and proofs
  use the `protSharedInsertReadCoinductive` prefix in Lean because
  they use the entry protector. The Rocq aliases keep the original
  `unprot_` prefix. Project the four arguments, allocate the
  pointer and the counter, do the target read and use
  `sim_while_while` with the existential counter, both local
  pairs and tags, both public heaplets and call ownership.
  Compare counters, do the source read only in the body,
  relate the environment and value at the indirect call, then
  increment both counters. The exit frees both places and ends
  the call. The proof term contains both protected read rules,
  the loop rule and `sim_call`. Clients close the examples as
  functions in an arbitrary well-formed program.

## tree_borrows/examples — protected stores, unprotected reads and pure steps

* protected/mutable_reorder_write_down_activated.v:9–174. Activate
  both sides by writing 0. The source alone writes 42. After the
  common call, use `safe_implies_write_place_result` on the source
  binding and `valueRel_length` to get singleton results. Keep
  `source_write_protected_active` and `target_write_protected_active`
  separate. The protected stores in all three examples use
  `write_range_to_to_list`, reducing the offset difference to zero.
  Free the local, publish the active tag using the result
  relation and end the call. Return the related first results.
* protected/mutable_reorder_write_up_activated.v:8–132. Activate
  with 13 on target and 42 on source before the call. The later
  source-only write of 13 permits publication. The paper variant
  (lines 8–145) calls two unknown functions with related environments,
  activates with 0 and 10 after the first call, writes 0 on the
  source after the second and returns the empty value. The test
  `paperWithClosures` binds both environments at the caller.
  At lines 53–56, `log_rel` computes the order `g_closure_arg`,
  `i`, `f_closure_arg` before reversion. The proof introduces the
  related arguments for `f`, then `i`, then those for `g`.
* unprotected/mutable_delete_read.v:8–133. A default mutable
  retag gives the reserved unique tag. Activate with related
  writes of 42 between the calls. Use the integer relation for
  the source-only read against the target constant. In
  shared_delete_read_escaped.v:8–137 the initial paired read
  precedes the call with an environment and a public pointer
  (`irred_conc` and `valueRel_app`). As at lines 47–48 the related
  environments are introduced before the two inputs for `i`.
  Convert evidence from the read for use by
  `source_copy_in_simulation`. The caller test
  supplies an arbitrary well-formed environment.
* unprotected/shared_delete_read_escaped_coinductive.v:38–321.
  Project five arguments and use the default retag. Unroll the
  source before `sim_copy`. Obtain both future read evidence and
  the current value relation, then unroll the target. A local
  `Persistent` instance unfolds `willReadInSimulation` for Lean
  synthesis (exception 2). Use source safety to distinguish
  the two outcomes of the first test call. In the continuing
  branch, do the first body call before invoking `sim_while_while`
  with the local heaplets, tag and public heaplets. The first
  body, repeated test and repeated body each use the saved
  evidence for a source-only read. The exit frees the local
  and returns 42. Check the contextual corollary at a caller.
* pure.v. `test1` computes the let-bound sum with `sim_pures`
  and closes the relation to 10 with `sim_val`.

## tree_borrows/read_read_reorder

* low_level.v:16–185. Keep separate success-commutation and
  persistence predicates for ordinary and optional arguments.
  Case-split on lazy permissions, protection and both relative
  positions. Only persistence uses `LazyPermWf`. The test exhibits
  the failure at a lazy active permission. Move an outside insertion
  through one location and then through a range by size induction.
  Prove success first, then specify the result by map extensionality.
* Lines 185–429. For a swap, first establish that the second
  operation is defined on the original memory. Specify the result
  of the remaining operation on the overlap, the two differences
  and the complement. For persistence, use the original well-formed
  lookup on the overlap. Lift through defaults to permissions and
  items, discharging default and explicit permission validity separately.
* Lines 430–645. Use `join_success_condition` on the mapped tree.
  Induct on trees with both relative positions determined by the
  same reference tree. Decompose each joined branch into the three
  successful option binds for the item, sibling and child. Move
  to the reference tree using the parent and
  immediate-parent equivalences. The local
  `tree_apply_access_only_cares_about_rel` in `ReadReadReorder`
  takes those two equivalences, distinct from the lemma in
  `BorLemmas` that takes pointwise equality of relative positions.
  Keep the second tag-preservation premise of `join_map_persistent`
  even though its proof only uses the first.
* Lines 646–891. Split on allocation equality. Use commutation and
  persistence for the two directions of `read_failure_preserved`.
  Transport tag presence when both sizes are positive in
  `copyEvt_commutes`, then invert the two-step list and reassemble
  it. The test permits overlapping reads from one allocation.
* equivalence_def.v:6–35. `NSteps` computes on the exact length
  with empty forks. `IdenticalStatesAfter` is directional.
  `NoTerminationWithin` permits stuck states. `EventuallyEqual`
  chooses one length before quantifying over well-formed states.
* read_reorder.v:6–113. Invert lets using the value test,
  `prim_base_step` with context induction or `prim_step_inv` with
  a last-frame decomposition. The two Rocq tactics named
  `solve_sub_redexes_are_values` in Tree Borrows map to one Lean
  implementation. The copy inversion excludes the
  commented-out failed read. Exchange distinct value substitutions
  by structural induction, with a list induction for cases.
* Lines 115–232. Invert four steps with both possible sizes of
  each copy. Keep the well-formedness premise of
  `read_reorder_onesided` even though the proof does not use it.
  In the two positive-size case, apply `copyEvt_commutes` directly.
  Reconstruct the other three cases with zero-copy constructors.
  The private `swapped_steps` factors the four repeated uses of
  filling, base steps and substitution exchange (Lean idiom 2).
  Separately exclude termination before the fourth step, then use
  both lemmas twice with the bindings exchanged. This is a sequential
  equivalence, with no disjointness condition on the locations.
  `swappedZeroReads` constructs an actual four-step execution and
  transports it to the opposite order.

import ERL

#print axioms ERL.Logic.TranslationObstruction.translated_valid
#print axioms ERL.Logic.TranslationObstruction.definition_valid_iff
#print axioms ERL.Logic.TranslationObstruction.no_reflecting_translation

#print axioms ERL.Logic.RealityReduct.linearCore_partialCore
#print axioms ERL.Logic.RealityReduct.partial_nondefinability
#print axioms ERL.Logic.RealityReduct.strict_partial_nondefinability

#print axioms ERL.Logic.Profiles.categorical_occurrence_iff
#print axioms ERL.Logic.Profiles.strict_occurrence_iff
#print axioms ERL.Logic.Profiles.strict_occurrence_not_growingBlock

#print axioms ERL.Logic.Profiles.strict_eternalD_disjoint
#print axioms ERL.Logic.Profiles.strictWitness_not_eternal
#print axioms ERL.Logic.Profiles.overlapWitness_closure
#print axioms ERL.Logic.Profiles.strict_eternalR_overlap

#print axioms ERL.Logic.Profiles.strictWitness_closure
#print axioms ERL.Logic.Profiles.strict_categorical_witness

#print axioms ERL.Logic.Profiles.er_valid
#print axioms ERL.Logic.Profiles.chi_somewhere
#print axioms ERL.Logic.Profiles.strict_er_valid
#print axioms ERL.Logic.Profiles.categorical_guarded

#print axioms ERL.Logic.Profiles.gbMono_valid
#print axioms ERL.Logic.Profiles.gb_valid

#print axioms ERL.Logic.Profiles.eterD_valid
#print axioms ERL.Logic.Profiles.eterR_valid

#print axioms ERL.Logic.Profiles.pres_valid
#print axioms ERL.Logic.Profiles.identification_correspondence

#print axioms ERL.Logic.RealityReduct.sat_withR
#print axioms ERL.Logic.RealityReduct.reduct_invariance
#print axioms ERL.Logic.RealityReduct.pair_classes
#print axioms ERL.Logic.RealityReduct.pure_nondefinability
#print axioms ERL.Logic.RealityReduct.strict_nondefinability

#print axioms ERL.Logic.Existence.sat_withE
#print axioms ERL.Logic.Existence.classes
#print axioms ERL.Logic.Existence.pure_nondefinability
#print axioms ERL.Logic.Existence.strict_nondefinability
#print axioms ERL.Logic.Existence.categorical_nondefinability

#print axioms ERL.Logic.Elimination.elim_noR
#print axioms ERL.Logic.Elimination.elim_sat

#print axioms ERL.Logic.Conservativity.translate
#print axioms ERL.Logic.Conservativity.conservative
#print axioms ERL.Logic.Conservativity.closed_conservative
#print axioms ERL.Logic.Conservativity.clean_erase

#print axioms ERL.Logic.RestrictedBarcan.linear_core
#print axioms ERL.Logic.RestrictedBarcan.categorical
#print axioms ERL.Logic.RestrictedBarcan.forward_failure
#print axioms ERL.Logic.RestrictedBarcan.converse_failure
#print axioms ERL.Logic.RestrictedBarcan.past_forward_failure
#print axioms ERL.Logic.RestrictedBarcan.past_converse_failure

#print axioms ERL.Logic.Named.alpha_complete
#print axioms ERL.Logic.Named.alpha_sound_heq
#print axioms ERL.Logic.Named.alpha_sound

#print axioms ERL.Logic.Named.collision_translates
#print axioms ERL.Logic.Named.collision_not_alpha
#print axioms ERL.Logic.Named.collision_left_nonprimitive
#print axioms ERL.Logic.Named.collision_right_primitive

#print axioms ERL.Logic.Named.fresh_not_mem
#print axioms ERL.Logic.Named.resolve_get
#print axioms ERL.Logic.Named.roundtrip

#print axioms ERL.Logic.Named.occursFree_correct
#print axioms ERL.Logic.Named.freeForCheck_correct
#print axioms ERL.Logic.Named.substitution_semantics
#print axioms ERL.Logic.Named.scoped_substitution_semantics
#print axioms ERL.Logic.Named.corresponds_extend
#print axioms ERL.Logic.Named.correspondence

/- Run with lake env lean ERL/Audit.lean after lake build. These reports cover
   the named results, including their transitive logical dependencies. -/
#print axioms ERL.Logic.val_subst
#print axioms ERL.Logic.sat_subst
#print axioms ERL.Logic.sat_allE
#print axioms ERL.Logic.sat_allR
#print axioms ERL.Logic.sat_existsE
#print axioms ERL.Logic.sat_existsR
#print axioms ERL.Logic.invariance
#print axioms ERL.Logic.barcan
#print axioms ERL.Logic.core_iff_inventory
#print axioms ERL.Logic.categorical_formula
#print axioms ERL.Logic.historical_preservation
#print axioms ERL.Logic.inventory_monotone
#print axioms ERL.Logic.Calculus.sound
#print axioms ERL.Logic.Consistency.no_derivation
#print axioms ERL.Logic.Consistency.witness_categorical
#print axioms ERL.Logic.Consistency.future_reality_not_valid
#print axioms ERL.Logic.Profiles.identified_not_strict
#print axioms ERL.Logic.Profiles.growingBlockOccurrence_monotone
#print axioms ERL.Branching.past_mem
#print axioms ERL.Branching.shared_past
#print axioms ERL.Branching.token_reality_history_iff
#print axioms ERL.Branching.historical_preservation_eval
#print axioms ERL.Branching.nonrecurrence_eval_iff
#print axioms ERL.Branching.nonrecurrence_iff_convex
#print axioms ERL.Branching.stit_factive
#print axioms ERL.Branching.dstit_factive
#print axioms ERL.Branching.corrected_status
#print axioms ERL.Branching.status_separation_history
#print axioms ERL.Branching.guaranteed_reality
#print axioms ERL.Branching.stit_future_eval_transfer
#print axioms ERL.Branching.Examples.missing_witness
#print axioms ERL.Physics.sliced_core
#print axioms ERL.Physics.sliced_strict_at_iff
#print axioms ERL.Physics.sliced_transport
#print axioms ERL.Physics.outcome_categorical
#print axioms ERL.Physics.outcome_strict
#print axioms ERL.Physics.outcome_strict_at_iff
#print axioms ERL.Physics.prediction_eq

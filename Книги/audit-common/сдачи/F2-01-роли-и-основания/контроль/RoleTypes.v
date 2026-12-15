From ToS Require Import Roles.
Definition quoted_type_1 := ltac:(let T := type of @check_role_positions_spec in exact T).
Check @check_role_positions_spec.
Print Assumptions quoted_type_1.
Definition quoted_type_2 := ltac:(let T := type of @unique_role_bearers_iff in exact T).
Check @unique_role_bearers_iff.
Print Assumptions quoted_type_2.
Definition quoted_type_3 := ltac:(let T := type of @grounded_unique_bearer in exact T).
Check @grounded_unique_bearer.
Print Assumptions quoted_type_3.
Definition quoted_type_4 := ltac:(let T := type of @L4_grounded_implies_no_orphans in exact T).
Check @L4_grounded_implies_no_orphans.
Print Assumptions quoted_type_4.
Definition quoted_type_5 := ltac:(let T := type of @err_cat_eq_dec in exact T).
Check @err_cat_eq_dec.
Print Assumptions quoted_type_5.
Definition quoted_type_6 := ltac:(let T := type of @err_element_not_rule in exact T).
Check @err_element_not_rule.
Print Assumptions quoted_type_6.
Definition quoted_type_7 := ltac:(let T := type of @err_rule_not_element in exact T).
Check @err_rule_not_element.
Print Assumptions quoted_type_7.
Definition quoted_type_8 := ltac:(let T := type of @role_instance_respects_P2 in exact T).
Check @role_instance_respects_P2.
Print Assumptions quoted_type_8.
Definition quoted_type_9 := ltac:(let T := type of @resolve_role_deterministic in exact T).
Check @resolve_role_deterministic.
Print Assumptions quoted_type_9.
Definition quoted_type_10 := ltac:(let T := type of @resolve_role_le_all_candidates in exact T).
Check @resolve_role_le_all_candidates.
Print Assumptions quoted_type_10.
Definition quoted_type_11 := ltac:(let T := type of @status_deterministic in exact T).
Check @status_deterministic.
Print Assumptions quoted_type_11.
Definition quoted_type_12 := ltac:(let T := type of @status_context_independent in exact T).
Check @status_context_independent.
Print Assumptions quoted_type_12.
Definition quoted_type_13 := ltac:(let T := type of @concrete_assignments_grounded in exact T).
Check @concrete_assignments_grounded.
Print Assumptions quoted_type_13.
Definition quoted_type_14 := ltac:(let T := type of @wf_L5_from_structure in exact T).
Check @wf_L5_from_structure.
Print Assumptions quoted_type_14.
Definition quoted_type_15 := ltac:(let T := type of @wf_has_L5 in exact T).
Check @wf_has_L5.
Print Assumptions quoted_type_15.
Definition quoted_type_16 := ltac:(let T := type of @zero_fulfills_zero_role in exact T).
Check @zero_fulfills_zero_role.
Print Assumptions quoted_type_16.
Definition quoted_type_17 := ltac:(let T := type of @succ_fulfills_successor_role in exact T).
Check @succ_fulfills_successor_role.
Print Assumptions quoted_type_17.
Definition quoted_type_18 := ltac:(let T := type of @nat_role_coverage in exact T).
Check @nat_role_coverage.
Print Assumptions quoted_type_18.
Definition quoted_type_19 := ltac:(let T := type of @nat_roles_disjoint in exact T).
Check @nat_roles_disjoint.
Print Assumptions quoted_type_19.
Definition quoted_type_20 := ltac:(let T := type of @ConcreteRoles.slot_zero_or_one in exact T).
Check @ConcreteRoles.slot_zero_or_one.
Print Assumptions quoted_type_20.
Definition quoted_type_21 := ltac:(let T := type of @ConcreteRoles.key_eq in exact T).
Check @ConcreteRoles.key_eq.
Print Assumptions quoted_type_21.
Definition quoted_type_22 := ltac:(let T := type of @ConcreteRoles.fill in exact T).
Check @ConcreteRoles.fill.
Print Assumptions quoted_type_22.
Definition quoted_type_23 := ltac:(let T := type of @ConcreteRoles.fill_at in exact T).
Check @ConcreteRoles.fill_at.
Print Assumptions quoted_type_23.
Definition quoted_type_24 := ltac:(let T := type of @ConcreteRoles.fill_other in exact T).
Check @ConcreteRoles.fill_other.
Print Assumptions quoted_type_24.
Definition quoted_type_25 := ltac:(let T := type of @ConcreteRoles.release in exact T).
Check @ConcreteRoles.release.
Print Assumptions quoted_type_25.
Definition quoted_type_26 := ltac:(let T := type of @ConcreteRoles.release_at in exact T).
Check @ConcreteRoles.release_at.
Print Assumptions quoted_type_26.
Definition quoted_type_27 := ltac:(let T := type of @ConcreteRoles.release_other in exact T).
Check @ConcreteRoles.release_other.
Print Assumptions quoted_type_27.
Definition quoted_type_28 := ltac:(let T := type of @ConcreteRoles.essential_has_one in exact T).
Check @ConcreteRoles.essential_has_one.
Print Assumptions quoted_type_28.
Definition quoted_type_29 := ltac:(let T := type of @role_instances_per_level in exact T).
Check @role_instances_per_level.
Print Assumptions quoted_type_29.
Definition quoted_type_30 := ltac:(let T := type of @err_category_exhaustive in exact T).
Check @err_category_exhaustive.
Print Assumptions quoted_type_30.
Definition quoted_type_31 := ltac:(let T := type of @err_categories_distinct in exact T).
Check @err_categories_distinct.
Print Assumptions quoted_type_31.
Definition quoted_type_32 := ltac:(let T := type of @math_status_eq_dec in exact T).
Check @math_status_eq_dec.
Print Assumptions quoted_type_32.
Definition quoted_type_33 := ltac:(let T := type of @ep_status_eq_dec in exact T).
Check @ep_status_eq_dec.
Print Assumptions quoted_type_33.
Definition quoted_type_34 := ltac:(let T := type of @status_assignment_deterministic in exact T).
Check @status_assignment_deterministic.
Print Assumptions quoted_type_34.
Definition quoted_type_35 := ltac:(let T := type of @vertical_deps_acyclic in exact T).
Check @vertical_deps_acyclic.
Print Assumptions quoted_type_35.
Definition quoted_type_36 := ltac:(let T := type of @wf4_implies_category_separation in exact T).
Check @wf4_implies_category_separation.
Print Assumptions quoted_type_36.
Definition quoted_type_37 := ltac:(let T := type of @wf4_no_self_dep in exact T).
Check @wf4_no_self_dep.
Print Assumptions quoted_type_37.
Definition quoted_type_38 := ltac:(let T := type of @circular_dep_is_paradox in exact T).
Check @circular_dep_is_paradox.
Print Assumptions quoted_type_38.
Definition quoted_type_39 := ltac:(let T := type of @russell_is_circular_status in exact T).
Check @russell_is_circular_status.
Print Assumptions quoted_type_39.
Definition quoted_type_40 := ltac:(let T := type of @liar_is_circular_status in exact T).
Check @liar_is_circular_status.
Print Assumptions quoted_type_40.
Definition quoted_type_41 := ltac:(let T := type of @no_fixpoint_no_status in exact T).
Check @no_fixpoint_no_status.
Print Assumptions quoted_type_41.
Definition quoted_type_42 := ltac:(let T := type of @negb_no_fixpoint in exact T).
Check @negb_no_fixpoint.
Print Assumptions quoted_type_42.
Definition quoted_type_43 := ltac:(let T := type of @well_formed_no_paradox in exact T).
Check @well_formed_no_paradox.
Print Assumptions quoted_type_43.

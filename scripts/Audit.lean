module

import Daidalus
import Lean.Util.CollectAxioms

open Lean Elab Command

/- Audit every exported declaration in this project's namespace, including unused
definitions. Collecting dependencies is transitive: an admitted proof or a hidden
axiom in an imported proof is rejected, even when it is not visible in the source. -/
run_cmd do
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let ports : Array Name := #[
    `Daidalus.vertical_WCV_symm,
    `Daidalus.vertical_WCV_rewrite,
    `Daidalus.coalt_entry_exit_def,
    `Daidalus.vertical_WCV_interval_def,
    `Daidalus.EntryExit.nonempty_def,
    `Daidalus.EntryExit.nonempty_subint,
    `Daidalus.tcpa_symm,
    `Daidalus.max_tvar_symm,
    `Daidalus.min_tvar_symm,
    `Daidalus.tau_tca,
    `Daidalus.horizontal_WCV_symm,
    `Daidalus.horizontal_WCV_incl,
    `Daidalus.horizontal_WCV_tcpa_symm,
    `Daidalus.horizontal_WCV_tcpa_rew,
    `Daidalus.horizontal_WCV_tcpa_eq,
    `Daidalus.horizontal_WCV_tcpa_interval_def,
    `Daidalus.horizontal_WCV_tcpa0_interval_def,
    `Daidalus.horizontal_WCV_tcpa_interval_eq,
    `Daidalus.horizontal_WCV_tcpa_interval_correct,
    `Daidalus.horizontal_WCV_tcpa_interval_sound,
    `Daidalus.horizontal_interval_correct_is_sound,
    `Daidalus.WCV_symmetric,
    `Daidalus.WCV_inclusion_trans,
    `Daidalus.WCV_inclusion,
    `Daidalus.WCV_interval_sound,
    `Daidalus.WCV_interval_correct,
    `Daidalus.WCV_detection_correct,
    `Daidalus.WCV_locally_convex,
    `Daidalus.tau_mod_eq,
    `Daidalus.tau_mod_current,
    `Daidalus.tau_mod_tca,
    `Daidalus.tau_mod_Theta_D,
    `Daidalus.horizontal_RA_at_rewrite,
    `Daidalus.RA2D_interval_def,
    `Daidalus.RA2D_entry_le_Theta,
    `Daidalus.taumod_symm,
    `Daidalus.horizontal_WCV_taumod_symm,
    `Daidalus.horizontal_WCV_taumod_RA,
    `Daidalus.horizontal_WCV_taumod_rew,
    `Daidalus.horizontal_WCV_taumod_interval_rew_def,
    `Daidalus.horizontal_WCV_taumod_interval_eq,
    `Daidalus.horizontal_WCV_taumod_interval_def,
    `Daidalus.horizontal_WCV_taumod_interval_correct,
    `Daidalus.horizontal_WCV_taumod_interval_sound,
    `Daidalus.taumod_le_tcpa,
    `Daidalus.WCV_taumod_symmetric,
    `Daidalus.WCV_taumod_local_convexity,
    `Daidalus.WCV_taumod_interval_correct,
    `Daidalus.WCV_taumod_detection_correct,
    `Daidalus.pre_Delta_ge_0,
    `Daidalus.tep_symm,
    `Daidalus.horizontal_WCV_tep_symm,
    `Daidalus.horizontal_WCV_tep_eq,
    `Daidalus.horizontal_WCV_tep_rew,
    `Daidalus.horizontal_WCV_tep_interval_def,
    `Daidalus.horizontal_WCV_tep_interval_correct,
    `Daidalus.horizontal_WCV_tep_interval_sound,
    `Daidalus.WCV_tep_symmetric,
    `Daidalus.WCV_tep_local_convexity,
    `Daidalus.WCV_tep_interval_correct,
    `Daidalus.WCV_tep_detection_correct,
    `Daidalus.safe_tau_symm,
    `Daidalus.horizontal_WCV_tau_symm,
    `Daidalus.horizontal_WCV_tau_rew,
    `Daidalus.horizontal_WCV_tau_interval_sound,
    `Daidalus.WCV_tau_symmetric,
    `Daidalus.WCV_tau_non_symmetric,
    `Daidalus.WCV_tau_interval_sound,
    `Daidalus.WCV_tau_detection_correct,
    `Daidalus.tcpa_le_tau,
    `Daidalus.tep_le_taumod,
    `Daidalus.WCV_taumod_inclusion,
    `Daidalus.WCV_tcpa_inclusion,
    `Daidalus.WCV_tau_inclusion,
    `Daidalus.horizontal_decreasing,
    `Daidalus.horizontal_shift,
    `Daidalus.horizontal_correct_shift,
    `Daidalus.horizontal_correct_shift2,
    `Daidalus.horizontal_correct_exit_shift,
    `Daidalus.vertical_entry_tcoa_ge_0,
    `Daidalus.vertical_entry_tcoa_singleton,
    `Daidalus.Theta_H_ge2,
    `Daidalus.vertical_entry_tcoa_vz_eq_0,
    `Daidalus.vertical_entry_tcoa_leq_a,
    `Daidalus.vertical_entry_tcoa_leq_b,
    `Daidalus.vertical_entry_tcoa_leq_c,
    `Daidalus.Theta_H_sub2,
    `Daidalus.vertical_entry_tcoa_leq,
    `Daidalus.vertical_exit_tcoa_eq_0,
    `Daidalus.wcv_entry_tcoa_nonempty,
    `Daidalus.wcv_entry_tcoa_leq_lem,
    `Daidalus.wcv_entry_tcoa_leq,
    `Daidalus.dot_at_neg_deriv_domain,
    `Daidalus.dot_at_neg_not_one_element,
    `Daidalus.tau_current_min_unbounded_def,
    `Daidalus.tau_current_at_Delta_0,
    `Daidalus.nom_tau_dot_lt,
    `Daidalus.tau_current_min_unbounded_attained,
    `Daidalus.tau_current_decreasing,
    `Daidalus.tau_current_decreasing_Delta_nonneg,
    `Daidalus.tau_current_increasing,
    `Daidalus.nom_tau_dot_lt2,
    `Daidalus.nominal_tau_def,
    `Daidalus.min_tau_dot_lt,
    `Daidalus.nominal_tau_min,
    `Daidalus.min_tau_Delta_nonneg,
    `Daidalus.min_tau_def,
    `Daidalus.min_tau_def_B_dot_nonneg,
    `Daidalus.ra_tau_def,
    `Daidalus.RA2D_def]
  let mut declarations : Nat := 0
  for name in ports do
    unless (← getEnv).contains name do
      throwError "Mapped source result is missing: {name}"
    logInfo m!"{name}: {← collectAxioms name}"
  for (name, _) in (← getEnv).constants.toList do
    if (`Daidalus).isPrefixOf name then
      declarations := declarations + 1
      let axioms ← collectAxioms name
      for ax in axioms do
        unless allowed.contains ax do
          throwError "{name} depends on forbidden axiom {ax}"
  if declarations < ports.size then
    throwError "The namespace audit found fewer declarations than the mapped results."
  logInfo m!"AUDIT PASSED: {declarations} declarations, {ports.size} mapped source results; only standard foundational axioms."

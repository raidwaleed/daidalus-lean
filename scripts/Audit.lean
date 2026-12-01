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
    `Daidalus.WCV_locally_convex]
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

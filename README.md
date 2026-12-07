# DAIDALUS well-clear proofs in Lean 4 (experimental)

[![Lean proof checks](https://github.com/raidwaleed/daidalus-lean/actions/workflows/lean.yml/badge.svg)](https://github.com/raidwaleed/daidalus-lean/actions/workflows/lean.yml)

An independent Lean 4 formalization and verified executable detector based on NASA's DAIDALUS PVS specification. It currently ports **110 named source results** (lemmas and theorems) covering **all four WellClear detectors** (`safe_tau`, `tcpa`, `taumod`, and `tep`), the complete four-detector inclusion lattice (`WCV_tau ⊆ WCV_tcpa ⊆ WCV_taumod ⊆ WCV_tep`), 100% of `horizontal_WCV.pvs` (including shift and persistence properties), all vertical/3D TCOA sensitivity bounds (`vertical_WCV_props.pvs`, `WCV_props.pvs`), the general unequal-threshold `tcpa0` interval, and all 25 named TCAS II lemmas (`tcas_tau.pvs`, `horizontal_RA.pvs`, `tcasra2d.pvs`). Every named lemma in the vendored `WellClear` theories is ported except three hardcoded counterexample helpers superseded by a general proof (see [SOURCE_MAP.md](SOURCE_MAP.md#coverage-summary)). Ten additional PVS subtype judgements are preserved in Lean proofs and constructors, separately from the result count.

In addition to the real-valued specification proofs, the repository includes:
- **Four-parameter monotonicity and RTCA DO-365 multi-level threshold alerting** (`Daidalus/Alerting.lean`), proving nested-volume monotonicity across Preventive, Corrective, and Warning alert tiers. `threshAlert` / `alertLevel` also alert on single-instant warnings, so they can alert where NASA's alertor does not.
- **PVS-faithful strict threshold alerting** (`Daidalus/AlertingStrict.lean`): `threshAlertStrict` / `alertLevelStrict` alert only on a conflict interval of positive duration, as NASA's `alertor_from_conf` (`exit - entry > 0`) does. `threshAlertStrict` implies `threshAlert` (`threshAlert_of_strict`), the converse fails (`threshAlert_not_strict_example`), and both strict predicates are monotone under nested volumes. Computable counterparts `threshAlertStrictQ` / `alertLevelStrictQ` (`Daidalus/ComputableStrict.lean`, zero Mathlib) are proved exactly equal to them (`threshAlertStrictQ_iff`, `alertLevelStrictQ_eq`).
- **A zero-dependency executable exact-rational (`Rat`) decision procedure and multi-level threshold alertor** (`Daidalus/ComputableCore.lean`) that eliminates `Real.sqrt` without approximation via exact degree-2 rational inequalities, together with **exact bidirectional refinement proofs** (`wcvTaumodDetectQ_iff`, `wcvTaumodDetectQ_iff_exists`, `alertLevelQ_eq` in `Daidalus/ComputableTaumod.lean`) linking them to the real-valued `ℝ` specification. The native binary `.lake/build/bin/daidalus_eval` (zero Mathlib runtime dependencies) runs the detector `wcvTaumodDetectQ` only; it rejects lookahead windows outside the refinement theorem's domain (`0 ≤ B`, `0 < T`). `Daidalus/EvalSpec.lean` proves that its post-parsing dispatch (`evalRats` / `evalLine`) answers only on valid windows and thresholds and that its answer equals the real-valued `∃ t ∈ [B,T], WCVTaumod` statement (`evalRats_ok_spec`, `evalRats_total`, `evalLine_ok_spec`). The only unverified steps are `String.toInt?` / `toNat?` / `splitOn` reading the decimal tokens, and output printing.

All three locally convex detectors — **TCPA**, operational **modified-tau (`taumod`)** (RTCA DO-365 / FAA Detect-and-Avoid standard), and **time-to-entry-point (`tep`)** — have complete 2D and 3D interval-correctness, interval-soundness, detection-correctness, symmetry, and local-convexity proofs. The fourth detector, **range/range-rate (`safe_tau`)**, is proved **not locally convex for every `TAU > 0`** (strengthening NASA's hardcoded `DTHR = 1 nmi, TAU = 30` counterexample), yet still achieves 2D/3D interval soundness (`WCV_tau_interval_sound`) and exact 3D existential detection (`WCV_tau_detection_correct`) from soundness alone. All six theorems of `WCV_inclusion.pvs` establish the complete 3D inclusion lattice `WCV_tau ⊆ WCV_tcpa ⊆ WCV_taumod ⊆ WCV_tep`.

This is a first component of a possible DAIDALUS port. It has no NASA endorsement or affiliation.

## What is proved

| NASA PVS result | Lean declaration | Meaning |
| --- | --- | --- |
| `vertical_WCV_symm` | `Daidalus.vertical_WCV_symm` | Exchanging the aircraft preserves the vertical warning condition. |
| `vertical_WCV_rewrite` | `Daidalus.vertical_WCV_rewrite` | The warning condition agrees with the piecewise time-to-coaltitude test. |
| `coalt_entry_exit_def` | `Daidalus.coalt_entry_exit_def` | For nonzero vertical speed, warning times form the computed closed interval. |
| `vertical_WCV_interval_def` | `Daidalus.vertical_WCV_interval_def` | Clipping that interval to the lookahead window is exact, including endpoints and zero speed. |
| `nonempty_def` | `Daidalus.EntryExit.nonempty_def` | A nonempty interval has a witness time in the lookahead window, and conversely. |
| `nonempty_subint` | `Daidalus.EntryExit.nonempty_subint` | An interval containing a nonempty subinterval is nonempty. |
| `timevars.tcpa_symm` | `Daidalus.tcpa_symm` | Time of closest approach is preserved when exchanging aircraft. |
| `max_tvar_symm` | `Daidalus.max_tvar_symm` | Max symmetrization produces a symmetric time variable. |
| `min_tvar_symm` | `Daidalus.min_tvar_symm` | Min symmetrization produces a symmetric time variable. |
| `tau_tca` | `Daidalus.tau_tca` | Under strict convergence, tau is at least the time of closest approach. |
| `horizontal_WCV_symm` | `Daidalus.horizontal_WCV_symm` | A symmetric time variable produces a symmetric horizontal warning condition. |
| `horizontal_WCV_incl` | `Daidalus.horizontal_WCV_incl` | The source's time-variable ordering implies the corresponding warning inclusion. |
| `horizontal_WCV_tcpa_symm` | `Daidalus.horizontal_WCV_tcpa_symm` | The TCPA warning condition is symmetric. |
| `horizontal_WCV_tcpa_rew` | `Daidalus.horizontal_WCV_tcpa_rew` | Outside the distance threshold, TCPA warnings require strict convergence, a close enough miss distance, and a time within threshold. |
| `horizontal_WCV_tcpa_eq` | `Daidalus.horizontal_WCV_tcpa_eq` | The generic TCPA warning agrees with the earlier `tcpa0` predicate at equal distance/miss-distance thresholds. |
| `horizontal_WCV_tcpa_interval_def` | `Daidalus.horizontal_WCV_tcpa_interval_def` | The original horizontal algorithm returns exactly all warning times in the closed lookahead. |
| `horizontal_WCV_tcpa_interval_eq` | `Daidalus.horizontal_WCV_tcpa_interval_eq` | The TCPA and imported equal-threshold `tcpa0` interval algorithms have identical endpoints. |
| `horizontal_WCV_tcpa_interval_correct` | `Daidalus.horizontal_WCV_tcpa_interval_correct` | The algorithm satisfies the source's generic horizontal interval correctness predicate. |
| `horizontal_WCV_tcpa_interval_sound` | `Daidalus.horizontal_WCV_tcpa_interval_sound` | Warning boundaries are valid, times outside the interval do not warn, and every future warning yields a nonempty interval. |
| `horizontal_interval_correct_is_sound` | `Daidalus.horizontal_interval_correct_is_sound` | Generic horizontal interval correctness implies the source's soundness predicate. |
| `WCV_symmetric` | `Daidalus.WCV_symmetric` | A symmetric horizontal time variable gives a symmetric three-dimensional warning condition. |
| `WCV_inclusion_trans` | `Daidalus.WCV_inclusion_trans` | Three-dimensional warning inclusion is transitive. |
| `WCV_inclusion` | `Daidalus.WCV_inclusion` | The source's reversed time-variable ordering implies three-dimensional warning inclusion. |
| `WCV_interval_correct` | `Daidalus.WCV_interval_correct` | With a correct horizontal algorithm, the composed interval contains exactly all simultaneous three-dimensional warning times. |
| `WCV_interval_sound` | `Daidalus.WCV_interval_sound` | A sound horizontal algorithm yields a sound combined interval; full horizontal correctness is not assumed. |
| `WCV_detection_correct` | `Daidalus.WCV_detection_correct` | For a valid positive-duration window, detection is equivalent to existence of a simultaneous warning time. |
| `WCV_locally_convex` | `Daidalus.WCV_locally_convex` | Existence of a correct horizontal interval algorithm excludes warning/nonwarning/warning gaps along a constant-velocity encounter. |
| `tau_mod_eq` | `Daidalus.tau_mod_eq` | Under nonzero dot product, range/range-rate `tau_mod` equals `(DTHR^2 - sqNorm s) / (s·v)`. |
| `tau_mod_current` | `Daidalus.tau_mod_current` | `tau_mod` on relative state agrees with `tau_current` on ownship/intruder states. |
| `tau_mod_tca` | `Daidalus.tau_mod_tca` | Under strict convergence and nonnegative `Delta`, modified tau is at most the time of closest approach. |
| `tau_mod_Theta_D` | `Daidalus.tau_mod_Theta_D` | Outside `DTHR` with nonnegative `Delta` and strict convergence, entry time `Theta_D(-1)` is at most `tau_mod`. |
| `horizontal_RA_at_rewrite` | `Daidalus.horizontal_RA_at_rewrite` | TCAS II horizontal RA at time `t ≥ 0` rewrites to proximity or the quadratic `taumod` inequality. |
| `RA2D_interval_def` | `Daidalus.RA2D_interval_def` | TCAS II `RA2D_interval` characterizes `horizontal_RA_at` over `[B, T]`. |
| `RA2D_entry_le_Theta` | `Daidalus.RA2D_entry_le_Theta` | Under `Delta ≥ 0`, the lower `taumod` quadratic root is at most the horizontal entry time `Theta_D(-1)`. |
| `taumod_symm` | `Daidalus.taumod_symm` | Modified tau is preserved when exchanging aircraft. |
| `horizontal_WCV_taumod_symm` | `Daidalus.horizontal_WCV_taumod_symm` | The horizontal `taumod` warning condition is symmetric. |
| `horizontal_WCV_taumod_RA` | `Daidalus.horizontal_WCV_taumod_RA` | Horizontal `taumod` well-clear violation is equivalent to TCAS II horizontal RA plus future `DTHR` proximity. |
| `horizontal_WCV_taumod_rew` | `Daidalus.horizontal_WCV_taumod_rew` | Outside `DTHR`, horizontal `taumod` requires strict convergence, close enough miss distance, and `tau_mod ≤ TAUMOD`. |
| `horizontal_WCV_taumod_interval_rew_def` | `Daidalus.horizontal_WCV_taumod_interval_rew_def` | The `RA2D`-derived clipped interval with HMD filter characterizes horizontal `taumod` warnings in `[0, T]`. |
| `horizontal_WCV_taumod_interval_eq` | `Daidalus.horizontal_WCV_taumod_interval_eq` | The direct quadratic `taumod` interval algorithm and the `RA2D`-derived interval have identical endpoints. |
| `horizontal_WCV_taumod_interval_def` | `Daidalus.horizontal_WCV_taumod_interval_def` | The direct `horizontal_WCV_taumod_interval` algorithm returns exactly all horizontal `taumod` warning times in `[0, T]`. |
| `horizontal_WCV_taumod_interval_correct` | `Daidalus.horizontal_WCV_taumod_interval_correct` | `horizontalTaumodInterval` satisfies NASA's generic horizontal interval correctness predicate. |
| `horizontal_WCV_taumod_interval_sound` | `Daidalus.horizontal_WCV_taumod_interval_sound` | `horizontalTaumodInterval` satisfies NASA's generic horizontal interval soundness predicate. |
| `taumod_le_tcpa` | `Daidalus.taumod_le_tcpa` | On `pre_le?` states, `taumod ≤ tcpa`. |
| `WCV_taumod_symmetric` | `Daidalus.WCV_taumod_symmetric` | Three-dimensional `WCV_taumod` is symmetric under aircraft exchange. |
| `WCV_taumod_local_convexity` | `Daidalus.WCV_taumod_local_convexity` | Three-dimensional `WCV_taumod` is locally convex along constant-velocity encounters. |
| `WCV_taumod_interval_correct` | `Daidalus.WCV_taumod_interval_correct` | Three-dimensional `WCV_taumod_interval` contains exactly all simultaneous `taumod` warning times in `[B, T]`. |
| `WCV_taumod_detection_correct` | `Daidalus.WCV_taumod_detection_correct` | Three-dimensional `WCV_taumod_detection` holds iff a simultaneous `taumod` warning occurs in `[B, T]`. |
| `pre_Delta_ge_0` | `Daidalus.pre_Delta_ge_0` | Every `pre_le?` state has nonnegative horizontal discriminant `Delta`. |
| `tep_symm` | `Daidalus.tep_symm` | Time to entry point is preserved when exchanging aircraft. |
| `horizontal_WCV_tep_symm` | `Daidalus.horizontal_WCV_tep_symm` | The horizontal `tep` warning condition is symmetric. |
| `horizontal_WCV_tep_eq` | `Daidalus.horizontal_WCV_tep_eq` | Horizontal `tep` agrees with `horizontal_WCV_tep_def`. |
| `horizontal_WCV_tep_rew` | `Daidalus.horizontal_WCV_tep_rew` | Outside `DTHR`, horizontal `tep` requires strict convergence, close enough miss distance, and `Theta_D(-1) ≤ TEP`. |
| `horizontal_WCV_tep_interval_def` | `Daidalus.horizontal_WCV_tep_interval_def` | `horizontal_WCV_tep_interval` returns exactly all horizontal `tep` warning times in `[0, T]`. |
| `horizontal_WCV_tep_interval_correct` | `Daidalus.horizontal_WCV_tep_interval_correct` | `horizontalTepInterval` satisfies generic horizontal interval correctness. |
| `horizontal_WCV_tep_interval_sound` | `Daidalus.horizontal_WCV_tep_interval_sound` | `horizontalTepInterval` satisfies generic horizontal interval soundness. |
| `WCV_tep_symmetric` | `Daidalus.WCV_tep_symmetric` | Three-dimensional `WCV_tep` is symmetric under aircraft exchange. |
| `WCV_tep_local_convexity` | `Daidalus.WCV_tep_local_convexity` | Three-dimensional `WCV_tep` is locally convex along constant-velocity encounters. |
| `WCV_tep_interval_correct` | `Daidalus.WCV_tep_interval_correct` | Three-dimensional `WCV_tep_interval` contains exactly all simultaneous `tep` warning times in `[B, T]`. |
| `WCV_tep_detection_correct` | `Daidalus.WCV_tep_detection_correct` | Three-dimensional `WCV_tep_detection` holds iff a simultaneous `tep` warning occurs in `[B, T]`. |
| `safe_tau_symm` | `Daidalus.safe_tau_symm` | `safe_tau` is preserved when exchanging aircraft. |
| `horizontal_WCV_tau_symm` | `Daidalus.horizontal_WCV_tau_symm` | The horizontal `safe_tau` warning condition is symmetric. |
| `horizontal_WCV_tau_rew` | `Daidalus.horizontal_WCV_tau_rew` | Outside `DTHR`, horizontal `safe_tau` requires strict convergence, close enough miss distance, and `tau ≤ TAU`. |
| `horizontal_WCV_tau_interval_sound` | `Daidalus.horizontal_WCV_tau_interval_sound` | `horizontalTauInterval` satisfies NASA's soundness-only horizontal interval predicate. |
| `WCV_tau_symmetric` | `Daidalus.WCV_tau_symmetric` | Three-dimensional `WCV_tau` is symmetric under aircraft exchange. |
| `WCV_tau_non_symmetric` | `Daidalus.WCV_tau_non_symmetric` | Three-dimensional `WCV_tau` is not locally convex at `DTHR = 1 nmi, TAU = 30` (derived from universal `WCV_tau_not_locally_convex` for all `TAU > 0`). |
| `WCV_tau_interval_sound` | `Daidalus.WCV_tau_interval_sound` | Three-dimensional `WCV_tau_interval` satisfies NASA's soundness-only interval predicate. |
| `WCV_tau_detection_correct` | `Daidalus.WCV_tau_detection_correct` | Three-dimensional `WCV_tau_detection` is still exact for existential detection, proved from soundness alone. |
| `tcpa_le_tau` | `Daidalus.tcpa_le_tau` | On `pre_le?` states, `tcpa ≤ safe_tau`. |
| `tep_le_taumod` | `Daidalus.tep_le_taumod` | On `pre_le?` states, `tep ≤ taumod`. |
| `WCV_taumod_inclusion` | `Daidalus.WCV_taumod_inclusion` | Three-dimensional inclusion `WCV_taumod ⊆ WCV_tep`. |
| `WCV_tcpa_inclusion` | `Daidalus.WCV_tcpa_inclusion` | Three-dimensional inclusions `WCV_tcpa ⊆ WCV_taumod` and `WCV_tcpa ⊆ WCV_tep`. |
| `WCV_tau_inclusion` | `Daidalus.WCV_tau_inclusion` | Three-dimensional inclusions `WCV_tau ⊆ WCV_tcpa`, `WCV_tau ⊆ WCV_taumod`, and `WCV_tau ⊆ WCV_tep`. |
| `horizontal_decreasing` | `Daidalus.horizontal_decreasing` | Advancing along a trajectory before entry never increases the relative entry time. |
| `horizontal_shift` | `Daidalus.horizontal_shift` | Shifting a sound horizontal interval by `t₁ ≤ entry` translates the entry time by `t₁`. |
| `horizontal_correct_shift` | `Daidalus.horizontal_correct_shift` | Shifting a correct horizontal interval yields entry `max(entry - t₁, 0)`. |
| `horizontal_correct_shift2` | `Daidalus.horizontal_correct_shift2` | Piecewise characterization of shifted entry time for a correct horizontal interval. |
| `horizontal_correct_exit_shift` | `Daidalus.horizontal_correct_exit_shift` | Piecewise characterization of shifted exit time for a correct horizontal interval. |
| `vertical_entry_tcoa_ge_0` | `Daidalus.vertical_entry_tcoa_ge_0` | Increasing `TCOA` preserves nonemptiness and cannot delay vertical entry. |
| `vertical_entry_tcoa_singleton` | `Daidalus.vertical_entry_tcoa_singleton` | If the larger-`TCOA` vertical interval is a singleton, the smaller-`TCOA` interval has identical endpoints. |
| `Theta_H_ge2` | `Daidalus.Theta_H_ge2` | Increasing altitude threshold moves vertical entry earlier. |
| `vertical_entry_tcoa_vz_eq_0` | `Daidalus.vertical_entry_tcoa_vz_eq_0` | At zero vertical speed, vertical entry is invariant under `TCOA`. |
| `vertical_entry_tcoa_leq_a` | `Daidalus.vertical_entry_tcoa_leq_a` | Vertical TCOA entry shift is zero when entry is already clipped at `B`. |
| `vertical_entry_tcoa_leq_b` | `Daidalus.vertical_entry_tcoa_leq_b` | Vertical TCOA entry shift equals `theta₁ - theta₂` when unclipped. |
| `vertical_entry_tcoa_leq_c` | `Daidalus.vertical_entry_tcoa_leq_c` | Vertical TCOA entry shift equals `theta₁ - B` in the half-clipped case. |
| `Theta_H_sub2` | `Daidalus.Theta_H_sub2` | Exact closed-form vertical entry shift `(zthr₂ - zthr₁) / |vz|`. |
| `vertical_entry_tcoa_leq` | `Daidalus.vertical_entry_tcoa_leq` | Full vertical TCOA entry-time shift bound for arbitrary vertical speed. |
| `vertical_exit_tcoa_eq_0` | `Daidalus.vertical_exit_tcoa_eq_0` | Vertical exit time is invariant under increasing `TCOA`. |
| `wcv_entry_tcoa_nonempty` | `Daidalus.wcv_entry_tcoa_nonempty` | Increasing `TCOA` preserves 3D nonemptiness and cannot delay 3D entry. |
| `wcv_entry_tcoa_leq_lem` | `Daidalus.wcv_entry_tcoa_leq_lem` | Auxiliary 3D TCOA entry-time shift bound. |
| `wcv_entry_tcoa_leq` | `Daidalus.wcv_entry_tcoa_leq` | Main 3D TCOA entry-time shift upper bound for any correct horizontal detector. |
| `horizontal_WCV_tcpa0_interval_def` | `Daidalus.horizontal_WCV_tcpa0_interval_def` | The general `tcpa0` interval algorithm (unequal `TCPA`, `DMOD`, `HMD`) returns exactly all warning times in `[0, T]`. |
| `dot_at_neg_deriv_domain` | `Daidalus.dot_at_neg_deriv_domain` | `{r | dot_at(r) < 0}` is a derivative domain (pvslib `deriv_domain?`, transcribed verbatim). |
| `dot_at_neg_not_one_element` | `Daidalus.dot_at_neg_not_one_element` | `{r | dot_at(r) < 0}` is not a one-element set. |
| `tau_current_min_unbounded_def` | `Daidalus.tau_current_min_unbounded_def` | For `Delta ≤ 0`, `tau_current ≥ 2√(-Delta)/sqv(v)` on strictly converging states outside `DMOD`. |
| `tau_current_at_Delta_0` | `Daidalus.tau_current_at_Delta_0` | For `Delta = 0`, the tau quotient is `-(s*v)/sqv(v) - r`. |
| `nom_tau_dot_lt` | `Daidalus.nom_tau_dot_lt` | The unbounded nominal tau time is strictly converging. |
| `tau_current_min_unbounded_attained` | `Daidalus.tau_current_min_unbounded_attained` | For `Delta < 0`, the minimum of `tau_current` is positive and attained at the unbounded nominal tau time. |
| `tau_current_decreasing` | `Daidalus.tau_current_decreasing` | For `Delta < 0`, `tau_current` strictly decreases up to its minimizer. |
| `tau_current_decreasing_Delta_nonneg` | `Daidalus.tau_current_decreasing_Delta_nonneg` | For `Delta ≥ 0`, `tau_current` strictly decreases while converging. |
| `tau_current_increasing` | `Daidalus.tau_current_increasing` | For `Delta < 0`, `tau_current` strictly increases after its minimizer. |
| `nom_tau_dot_lt2` | `Daidalus.nom_tau_dot_lt2` | The clipped nominal tau time is strictly converging. |
| `nominal_tau_def` | `Daidalus.nominal_tau_def` | `ra_tau?` holds iff `ra_tau_at` holds at the nominal tau time. |
| `min_tau_dot_lt` | `Daidalus.min_tau_dot_lt` | For `Delta < 0`, the time of minimum tau is strictly converging. |
| `nominal_tau_min` | `Daidalus.nominal_tau_min` | For `Delta < 0`, the time of minimum tau minimizes `tau_current` over the lookahead. |
| `min_tau_Delta_nonneg` | `Daidalus.min_tau_Delta_nonneg` | For `Delta ≥ 0`, the time of minimum tau minimizes range over the lookahead. |
| `min_tau_def` | `Daidalus.min_tau_def` | For `Delta < 0`, `ra_tau?` iff `ra_tau_at` at the time of minimum tau. |
| `min_tau_def_B_dot_nonneg` | `Daidalus.min_tau_def_B_dot_nonneg` | If already diverging at `B`, `ra_tau?` iff `ra_tau_at` at the time of minimum tau. |
| `ra_tau_def` | `Daidalus.ra_tau_def` | If converging at `B`, `ra_tau?` iff `horizontal_ra?`. |
| `RA2D_def` | `Daidalus.RA2D_def` | `horizontal_ra?` over `[B,T]` iff `RA2D` (`min_tau_undef`, or an RA at the time of minimum tau). |

Additional Lean-original theorems prove quadratic/root identities (`discr(a,b,c) = 4*Delta + TAUMOD^2*sqNorm(v)^2`), universal `WCV_tau` non-convexity (`WCV_tau_not_locally_convex` for every `TAU > 0`), `IntervalSoundFor.nonempty_iff`, four-parameter `WCVTaumod` monotonicity, RTCA DO-365 3-tier alerting (`alertLevel_three_tier_spec`, `alertLevelStrict_three_tier_spec`), exact computable `Rat` refinement (`wcvTaumodDetectQ_iff`, `wcvTaumodDetectQ_iff_exists`, `alertLevelQ_eq`, `threshAlertStrictQ_iff`, `alertLevelStrictQ_eq`), executable dispatch correctness (`evalRats_ok_spec`, `evalLine_ok_spec`), and agreement of the general `tcpa0` interval with the equal-threshold specialization (`horizontal_WCV_tcpa0_general_eq_specialized`). These derived instances and extensions are not counted as extra PVS source results.

## Build and check

Requires [Lean's elan toolchain manager](https://github.com/leanprover/elan). The project pins Lean **4.36.0**, mathlib **v4.36.0**, and the exact dependency commits in `lake-manifest.json`.

```sh
lake exe cache get
bash scripts/check.sh
```

`check.sh` builds the proofs, the zero-dependency native executable `.lake/build/bin/daidalus_eval`, and 262 kernel-checked regression examples (24 vertical, 25 horizontal predicate, 26 horizontal TCPA interval, 15 general `tcpa0` interval, 29 horizontal `taumod`, 10 TCAS II, 33 three-dimensional TCPA, 17 three-dimensional `taumod`, 35 `tep`/`safe_tau`/inclusion-lattice, 25 computable/alerting/sensitivity, 19 strict alerting, and 4 executable dispatch examples), treating warnings as errors. It then audits every exported `Daidalus` declaration for transitive axiom dependencies (permitting only `propext`, `Classical.choice`, and `Quot.sound`), explicitly checking all 110 mapped source results. It runs `scripts/diff_test.py` across 2,000 exact rational differential test cases against two Python oracles: a transliteration oracle (a line-for-line port of `wcvTaumodDetectQ`, which checks compilation, `Rat` arithmetic and parsing but not the algorithm) and an independent oracle that re-derives the answer from the real-valued definition of 3D `WCV_taumod` by locating every boundary time (exactly when rational, to 80 digits when irrational) and reports numerical ties as undecided rather than as agreement (2,000/2,000 agreed, 0 undecided, with both). It then checks that `daidalus_eval` rejects out-of-domain lookahead windows, and runs `scripts/check_docs.py`, which fails if the mapped-result list, the README table, `SOURCE_MAP.md`, or the result and example counts stated in the docs disagree.

In a one-off offline differential test against NASA's compiled C++ DAIDALUS v2.0.4 library (`larcfm::WCV_TAUMOD::WCV_interval` at the exact pinned commit `1c7b58e5`), `daidalus_eval` agreed on **1,500/1,500** randomized RTCA DO-365 and structured boundary encounters, while exposing **182** IEEE-754 / numerical-tolerance discrepancies across 500 adversarial boundary encounters (`Delta ≈ 0`, diagonal catastrophic cancellation, irrational-root rounding, and near-singleton intervals dropped by `LossData::conflict()`'s `Util::almost_less` guard). The C++ wrapper used for that run is not in this repository and CI does not run it, so these figures cannot currently be reproduced from the repository. See [VALIDATION.md](VALIDATION.md) and [VALIDATION.txt](VALIDATION.txt).

[GitHub Actions](https://github.com/raidwaleed/daidalus-lean/actions/workflows/lean.yml) runs `bash scripts/check.sh` from a fresh Ubuntu checkout on pushes and pull requests. The workflow installs the toolchain from `lean-toolchain` and uses mathlib's official dependency cache. GitHub caching of project build outputs is disabled, so the project's proof modules are rebuilt on every run.

## Source correspondence

The source is pinned to NASA DAIDALUS commit [`1c7b58e5525d5cca91cbbf4a8b7337a488243769`](https://github.com/nasa/daidalus/tree/1c7b58e5525d5cca91cbbf4a8b7337a488243769). Read [SOURCE_MAP.md](SOURCE_MAP.md) for the precise statement and type correspondence. Original PVS snapshots and notices are included under `upstream/`; the upstream agreement PDFs are preserved under `LICENSES/`.

NASA's [PVS README](https://github.com/nasa/daidalus/blob/1c7b58e5525d5cca91cbbf4a8b7337a488243769/PVS/README.md) reports 991 proofs/formulas across TCASII, WellClear, and DAIDALUS. That is upstream metadata: this pilot does not rerun PVS, and 110 named source results are not a measured percentage of the entire development, which also includes type-correctness obligations.

## Scope

- All specification proofs use exact real numbers (`ℝ`). `Daidalus/ComputableCore.lean` additionally supplies an executable exact-rational (`Rat`) decision procedure (run by `daidalus_eval`) and multi-level threshold alertor, both proved bidirectionally equivalent to the real-valued `WCVTaumod` specification on rational inputs; this still does not verify NASA's floating-point Java/C++ flight software.
- The vertical interval, all four horizontal WellClear detectors (`safe_tau`, `tcpa`, `taumod`, `tep`), 100% of `horizontal_WCV.pvs`, generic and concrete three-dimensional composition, `WCV_tau` non-convexity, the complete four-detector inclusion lattice (`WCV_inclusion.pvs`), vertical/3D TCOA sensitivity bounds (`vertical_WCV_props.pvs`, `WCV_props.pvs`), the general unequal-threshold `tcpa0` interval, all named TCAS II lemmas, threshold-based multi-level RTCA DO-365 alerting (including a PVS-faithful strict version), and exact computable `Rat` refinement are proved. Kinematic maneuver bands, recovery bands, and kinematic guidance remain unported; their PVS lies outside the vendored snapshot. Hysteresis, persistence, and M-of-N filtering exist only in NASA's Java/C++ code, not in the PVS. See [ROADMAP.md](ROADMAP.md).
- PVS proof objects are not translated or replayed. These are independent Lean proofs of manually translated statements. The correspondence map still benefits from NASA/domain review.
- No claim is made that this is the first Lean port. A limited public search did not establish novelty or rule out unpublished work.

## Remaining work

[ROADMAP.md](ROADMAP.md) inventories the remaining PVS theories (generic, kinematic, and recovery bands and the full alertor) and proposes milestones, starting with `los_and_cd` and the generic `real_bands` / `int_bands` / `mod_bands` theories. Source priorities remain open to NASA's feedback. No full-system verification or publication-novelty claim is made.

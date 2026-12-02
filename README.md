# DAIDALUS well-clear proofs in Lean 4 (experimental)

[![Lean proof checks](https://github.com/raidwaleed/daidalus-lean/actions/workflows/lean.yml/badge.svg)](https://github.com/raidwaleed/daidalus-lean/actions/workflows/lean.yml)

An independent, real-valued Lean 4 pilot based on NASA's DAIDALUS PVS specification. It currently ports **73 named source results** (lemmas and theorems) covering **all four WellClear detectors** (`safe_tau`, `tcpa`, `taumod`, and `tep`) and the complete four-detector inclusion lattice (`WCV_tau ⊆ WCV_tcpa ⊆ WCV_taumod ⊆ WCV_tep`): six in the vertical/interval theories, fourteen horizontal TCPA/foundation results, seven in generic 3D `WCV.pvs`, nine in `horizontal_WCV_taumod.pvs`, four in `WCV_taumod.pvs`, seven supporting TCAS II results (`tcas_tau.pvs`, `horizontal_RA.pvs`, `tcasra2d.pvs`), eight in `horizontal_WCV_tep.pvs`, four in `WCV_tep.pvs`, four in `horizontal_WCV_tau.pvs`, four in `WCV_tau.pvs`, and all six in `WCV_inclusion.pvs`. Ten additional PVS subtype judgements are preserved in Lean proofs and constructors, separately from the result count.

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

Additional Lean results prove quadratic/root identities (including `discr(a,b,c) = 4*Delta + TAUMOD^2*sqNorm(v)^2`), universal `WCV_tau` non-convexity (`WCV_tau_not_locally_convex` for every `TAU > 0`), `IntervalSoundFor.nonempty_iff`, endpoint bounds, and all-window detection extensions. These derived instances and extensions are not counted as extra source results.

## Build and check

Requires [Lean's elan toolchain manager](https://github.com/leanprover/elan). The project pins Lean **4.36.0**, mathlib **v4.36.0**, and the exact dependency commits in `lake-manifest.json`.

```sh
lake exe cache get
bash scripts/check.sh
```

`check.sh` builds the proofs and 189 concrete regression examples (24 vertical, 25 horizontal predicate, 26 horizontal TCPA interval, 29 horizontal `taumod`, 33 three-dimensional TCPA, 17 three-dimensional `taumod`, and 35 `tep`/`safe_tau`/inclusion-lattice examples), treating warnings as errors. It then audits every exported `Daidalus` declaration for transitive axiom dependencies. Only Lean's standard `propext`, `Classical.choice`, and `Quot.sound` are permitted. All 73 mapped source results are checked explicitly for presence.

The current build passes. Both an intentionally added axiom and an unfinished proof were rejected by negative-control checks. See [VALIDATION.md](VALIDATION.md) and [VALIDATION.txt](VALIDATION.txt).

[GitHub Actions](https://github.com/raidwaleed/daidalus-lean/actions/workflows/lean.yml) runs the same check from a fresh Ubuntu checkout on pushes and pull requests. The workflow installs the toolchain from `lean-toolchain` and uses mathlib's official dependency cache. GitHub caching of project build outputs is disabled, so the project's proof modules are rebuilt on every run.

## Source correspondence

The source is pinned to NASA DAIDALUS commit [`1c7b58e5525d5cca91cbbf4a8b7337a488243769`](https://github.com/nasa/daidalus/tree/1c7b58e5525d5cca91cbbf4a8b7337a488243769). Read [SOURCE_MAP.md](SOURCE_MAP.md) for the precise statement and type correspondence. Original PVS snapshots and notices are included under `upstream/`; the upstream agreement PDFs are preserved under `LICENSES/`.

NASA's [PVS README](https://github.com/nasa/daidalus/blob/1c7b58e5525d5cca91cbbf4a8b7337a488243769/PVS/README.md) reports 991 proofs/formulas across TCASII, WellClear, and DAIDALUS. That is upstream metadata: this pilot does not rerun PVS, and 73 named source results are not a measured percentage of the entire development, which also includes type-correctness obligations.

## Scope

- All mathematics here uses exact real numbers. The definitions are noncomputable specifications; this does not verify Java/C++ floating-point code or supply executable flight software.
- The vertical interval, all four horizontal WellClear detectors (`safe_tau`, `tcpa`, `taumod`, `tep`), generic and concrete three-dimensional composition, `WCV_tau` non-convexity, and the complete four-detector inclusion lattice (`WCV_inclusion.pvs`) are proved. Shift/monotonicity properties (`WCV_props`), general unequal-threshold `tcpa0`, alerting, maneuver bands, and kinematic guidance remain unported.
- PVS proof objects are not translated or replayed. These are independent Lean proofs of manually translated statements. The correspondence map still benefits from NASA/domain review.
- No claim is made that this is the first Lean port. A limited public search did not establish novelty or rule out unpublished work.

## Remaining work

Further proof work includes the remaining horizontal models and the later alerting/guidance layers, with source priorities open to NASA's feedback. No full-system verification or publication-novelty claim is made.

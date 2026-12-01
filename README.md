# DAIDALUS well-clear proofs in Lean 4 (experimental)

[![Lean proof checks](https://github.com/raidwaleed/daidalus-lean/actions/workflows/lean.yml/badge.svg)](https://github.com/raidwaleed/daidalus-lean/actions/workflows/lean.yml)

An independent, real-valued Lean 4 pilot based on NASA's DAIDALUS PVS specification. It currently ports **27 named source results** (lemmas and theorems): six in the vertical/interval theories, fourteen horizontal results, and all seven in the three-dimensional `WCV.pvs` theory. This includes **all seven named lemmas in `horizontal_WCV_tcpa.pvs`**. Four additional PVS subtype judgements are preserved in Lean proofs and constructors, separately from the result count.

The concrete **three-dimensional TCPA detector** now has interval-correctness and detection-correctness proofs: it reports a warning exactly when the horizontal and vertical warning conditions hold simultaneously at some time in the requested window. The composition preserves NASA's vertical-first algorithm, including empty/singleton intervals and the shifted horizontal time frame. Generic correctness and soundness theorems retain their original assumptions; the concrete TCPA instances discharge those assumptions using the verified horizontal algorithm.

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

Additional Lean results prove quadratic/root identities, endpoint bounds, and the time-shift identities used in composition. `WCV_TCPA_interval_correct`, `WCV_TCPA_detection_correct`, `WCV_TCPA_interval_sound`, and `WCV_TCPA_locally_convex` instantiate the generic three-dimensional results with the verified TCPA algorithm. The detection theorem is additionally proved for singleton and reversed windows, preserving the source function's point-test and false-result branches. These derived instances and extensions are not counted as extra source results.

## Build and check

Requires [Lean's elan toolchain manager](https://github.com/leanprover/elan). The project pins Lean **4.36.0**, mathlib **v4.36.0**, and the exact dependency commits in `lake-manifest.json`.

```sh
lake exe cache get
bash scripts/check.sh
```

`check.sh` builds the proofs and 108 concrete regression examples (24 vertical, 25 horizontal predicate, 26 horizontal interval, 33 three-dimensional), treating warnings as errors. It then audits every exported `Daidalus` declaration for transitive axiom dependencies. Only Lean's standard `propext`, `Classical.choice`, and `Quot.sound` are permitted. All 27 mapped source results are checked explicitly for presence.

The current build passes. Both an intentionally added axiom and an unfinished proof were rejected by negative-control checks. See [VALIDATION.md](VALIDATION.md) and [VALIDATION.txt](VALIDATION.txt).

[GitHub Actions](https://github.com/raidwaleed/daidalus-lean/actions/workflows/lean.yml) runs the same check from a fresh Ubuntu checkout on pushes and pull requests. The workflow installs the toolchain from `lean-toolchain` and uses mathlib's official dependency cache. GitHub caching of project build outputs is disabled, so the project's proof modules are rebuilt on every run.

## Source correspondence

The source is pinned to NASA DAIDALUS commit [`1c7b58e5525d5cca91cbbf4a8b7337a488243769`](https://github.com/nasa/daidalus/tree/1c7b58e5525d5cca91cbbf4a8b7337a488243769). Read [SOURCE_MAP.md](SOURCE_MAP.md) for the precise statement and type correspondence. Original PVS snapshots and notices are included under `upstream/`; the upstream agreement PDFs are preserved under `LICENSES/`.

NASA's [PVS README](https://github.com/nasa/daidalus/blob/1c7b58e5525d5cca91cbbf4a8b7337a488243769/PVS/README.md) reports 991 proofs/formulas across TCASII, WellClear, and DAIDALUS. That is upstream metadata: this pilot does not rerun PVS, and 27 named source results are not a measured percentage of the entire development, which also includes type-correctness obligations.

## Scope

- All mathematics here uses exact real numbers. The definitions are noncomputable specifications; this does not verify Java/C++ floating-point code or supply executable flight software.
- The vertical and horizontal TCPA intervals, generic three-dimensional composition, and concrete three-dimensional TCPA detector are proved. The general unequal-threshold `tcpa0` detector, tau-modified detectors, TCASII, alerting, maneuver bands, and kinematic guidance remain unported.
- PVS proof objects are not translated or replayed. These are independent Lean proofs of manually translated statements. The correspondence map still benefits from NASA/domain review.
- No claim is made that this is the first Lean port. A limited public search did not establish novelty or rule out unpublished work.

## Remaining work

Further proof work includes the remaining horizontal models and the later alerting/guidance layers, with source priorities open to NASA's feedback. No full-system verification or publication-novelty claim is made.

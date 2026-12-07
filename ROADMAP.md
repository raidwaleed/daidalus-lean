# Roadmap: from well-clear detection to bands, recovery and alerting

Scoping document only. No Lean proofs are written here. Status of this repo at
`39e065d`: 91 named results ported (WellClear detectors, TCAS II pieces,
`Alerting.lean` threshold alerting, executable `Rat` detector).

## 0. Method and caveats

- Sources: `nasa/daidalus@1c7b58e5525d5cca91cbbf4a8b7337a488243769` (PVS/, Java/,
  C++/) and `nasa/pvslib@d70ebfc8fcd562699aea4bcccbaf3d2c4d66796f`. File lists come
  from the GitHub tree API; every file named below was downloaded at that SHA.
- Line counts are `wc -l` of the raw `.pvs`. "Named" = `LEMMA`/`THEOREM`/
  `COROLLARY`/`AXIOM` declarations outside `%` comments (no AXIOMs exist in
  `PVS/DAIDALUS`). Judgements and TCCs are not counted, matching how this repo
  counts. The commented-out `cyl_seq_prop` in `get_generic_bands.pvs` is excluded.
- The vendored `upstream/daidalus/PVS/DAIDALUS/` holds only 3 of the 26 theory files
  that exist at the pinned commit (`DWC`, `alerting`, `alertor`). All bands files
  are absent from the snapshot. A prerequisite for every milestone below is to
  vendor the remaining files and extend `upstream_manifest.json`.
- Proof scripts (`*.prf`) exist next to each theory at the pinned commit (e.g.
  `int_bands.prf` 777,963 bytes, `kinematic_trk_bands.prf` 1,135,413 bytes). They are
  a guide to proof structure, not something to translate mechanically.
- The vendored `PVS/README.md` reports "DAIDALUS [OK: 608 proofs]". That figure is
  well above the 79 named lemmas counted below; the difference is presumably TCC and
  judgement obligations (inference, not checked).

## 1. Inventory at the pinned commit

### 1.1 `PVS/DAIDALUS/` (26 theories, 5,087 lines, 79 named lemmas)

| Theory | Lines | Named | Role |
| --- | ---: | ---: | --- |
| `los_and_cd.pvs` | 163 | 2 | `ConfDetector` subtype, `cd2CD`/`cd2LOS`, `wcv_taumod_cd`, `cylinder_cd`. Imports `WellClear@WCV_taumod`. |
| `int_bands.pvs` | 539 | 19 | `IntBand`, `nat_bands`, `first_los_step`, `conflict_step`, `linvel`, repulsive-step search. |
| `real_bands.pvs` | 293 | 13 | `RealBand`, `scal`, `add`, `remove_last`, `append_realband_spec`. |
| `mod_bands.pvs` | 169 | 6 | `band_mod_2pi` (wrap bands into [0, 2pi)). |
| `kinematic_bands.pvs` | 205 | 5 | Generic `kinematic_bands` over a trajectory; `kinematic_bands_def/connected/increasing`. |
| `kinematic_bands_exist.pvs` | 206 | 3 | `red_band_exist_def`, `first_green_def`. |
| `combine_bands.pvs` | 225 | 7 | Left/right trajectories combined; `any_red_def`, `all_red_def`. |
| `kinematic_trk_bands.pvs` | 225 | 5 | Track bands (turn at rate omega). |
| `kinematic_gs_bands.pvs` | 214 | 4 | Ground-speed bands (horizontal acceleration). |
| `kinematic_vs_bands.pvs` | 219 | 4 | Vertical-speed bands (vertical acceleration). |
| `alt_bands.pvs` | 317 | 6 | Altitude bands incl. `instant_alt_bands_def`. |
| `alt_bands_range.pvs` | 210 | 1 | Range variant of altitude bands. Not imported by the alerting chain. |
| `inst_bands.pvs` | 250 | 3 | Instantaneous track/gs/vs bands (`instant_*_bands_def`). |
| `get_generic_bands.pvs` | 221 | 1 | `get_recovery`, `get_generic_band(s)`; lemma `cyl_meas_prop`. |
| `get_kinematic_bands_util.pvs` | 206 | 0 | `any_trk_red`, `any_vs_red`, `any_gs_red`, `any_alt_red`. |
| `get_kinematic_bands.pvs` | 190 | 0 | Per-dimension band pipelines with a cache record. |
| `kinematic_core.pvs` | 263 | 0 | `Parameters`, `UpdatedCore`, `pc_comp`. |
| `format_bands.pvs` | 170 | 0 | Region maps, `recovery_region_map`, `binarize_it`. |
| `time_to_violation.pvs` | 94 | 0 | `TTVL` list type. |
| `last_time_to_maneuver.pvs` | 110 | 0 | Imports `get_kinematic_bands`, `ereal`. |
| `get_resolution.pvs` | 158 | 0 | Preferred resolution from band lists. |
| `ereal.pvs` | 69 | 0 | Extended reals (`NaN`, `infty`, `neginfty`) as a union type. |
| `alertor.pvs` | 73 | 0 | `Region`, `WCVTable`, `AlertTable`, `Alertor`. |
| `alerting.pvs` | 148 | 0 | Threshold and bands alertors, `alert_from_at_list`, `alerting`. |
| `DWC.pvs`, `top.pvs` | 66, 84 | 0 | DO-365 constants; theory index. |

### 1.2 Answers to the four inventory questions

**(a) Kinematic and instantaneous bands.** `kinematic_trk_bands`, `kinematic_gs_bands`,
`kinematic_vs_bands`, `alt_bands` (kinematic: 5+4+4+6 = 19 named) on top of the generic
engine `int_bands` -> `real_bands` -> `mod_bands` -> `kinematic_bands` ->
`kinematic_bands_exist` -> `combine_bands` (19+13+6+5+3+7 = 53 named). Instantaneous
bands: `inst_bands` (3) plus `instant_alt_bands_def` in `alt_bands`. Bands are
discrete: finite step grids (`step`, `MaxNL`, `MaxNR`), lists of `IntBand`/`RealBand`,
conflict tested by an abstract `LOS`/`CD` pair constrained by
`detector?(LOS)(CD)` (`int_bands.pvs`). Nothing in `PVS/DAIDALUS` itself uses
derivatives, limits, or the intermediate value theorem.
Dependencies: `ACCoRD@Lookahead` (11 lines, 0 named), `ACCoRD@cd3d` (163 lines, 17
named), `ACCoRD@repulsive_iterative` (120 / 10), `ACCoRD@repulsive_vertical_it` (97 / 4),
`ACCoRD@vertical_los_crit_CA` (160 / 6), `aviation@kinematics_turn` (228 / 19),
`aviation@kinematics_gs_accel` (122 / 4), `aviation@kinematics_vs_accel` (180 / 5),
`aviation@vsLevelOut` (198 / 12), `trig@to2pi` (104 / 20), `structures@Maybe`, `listn`,
`vectors@vectors_3D` (444 / 146).
Direct-import counts only. A static transitive scan of imports from those roots
reaches 213 `.pvs` files, including 73 under `analysis/` and 12 under `vect_analysis/`
(mainly via `ACCoRD/cd2d` and `omega_2D`). That scan over-approximates real proof
dependence; the true need must be found by reading proofs.

**(b) Full alertor.** Import chain (one `IMPORTING` per theory, verified in source):

```
alerting -> get_kinematic_bands
  -> kinematic_core -> {kinematic_trk_bands, los_and_cd, alertor, time_to_violation,
                        TCASII@TCAS_tables, ACCoRD@vertical_los_crit_CA, vectors_3D, to2pi, listn}
  -> get_kinematic_bands_util -> {kinematic_trk/vs/gs_bands, inst_bands, alt_bands,
                                  get_generic_bands, kinematic_core, los_and_cd}
  -> get_generic_bands -> {TCASII@TCAS_tables, los_and_cd, real_bands, ereal, alertor,
                           reals@log_int, reals@best_rational}
  -> format_bands -> {real_bands, alertor, kinematic_core}
  -> alertor -> los_and_cd -> {WellClear@WCV_taumod, int_bands, TCASII@units}
kinematic_*_bands -> combine_bands -> kinematic_bands_exist -> kinematic_bands
                  -> mod_bands -> real_bands -> int_bands -> ACCoRD (cd3d, repulsive_*)
```

The closure of `alerting` inside `PVS/DAIDALUS` is 20 theories with 78 named lemmas
(everything except `alt_bands_range`). `alerting.pvs` and `alertor.pvs` themselves
have **zero** named lemmas: the alerting layer is definitions plus TCC obligations.
`alerting.pvs` calls `any_trk_red`, `any_vs_red`, `any_gs_red`, `any_alt_red` for
bands-based alerting and `wcv_taumod_cd` (`los_and_cd.pvs:138`) for threshold
alerting. The latter is the existing ported `WCV_taumod_interval`.

**(c) Recovery bands.** No dedicated theory. Recovery is inside
`get_generic_bands.pvs` (`Recovery` type at line 55, `get_recovery` at 144,
`get_generic_band` at 158 which re-runs the band search with `cylinder_cd` at a
recovery time), `format_bands.pvs` (`recovery_region_map`, line 156),
`get_kinematic_bands.pvs` (`recovery_map`, line 66), `kinematic_core.pvs`
(`recovery_stability_time`, `min_horizontal_recovery`, `min_vertical_recovery`).
One named lemma, `cyl_meas_prop`. Depends on `ACCoRD@cd3d` and
`TCASII@TCAS_tables`. `recovery_stability_time` is a plain real parameter.

**(d) Hysteresis / persistence / M-of-N: not present in PVS.** A case-insensitive
search of all 57 `.pvs` files under `PVS/` at the pinned commit for hysteresis,
persistence, M-of-N, sticky, latch, debounce finds nothing. Sensor-uncertainty (SUM)
and DTA logic are also absent from the PVS (only `contour_thr`, a plain real, appears in
`kinematic_core.pvs:79`). The logic exists only in the implementations
(`nasa/daidalus` at the same SHA):

- `Java/src/gov/nasa/larcfm/ACCoRD/BandsHysteresis.java` (528 lines): hysteresis time,
  persistence time, M-of-N over band colours, preferred-direction hysteresis.
- `.../BandsMofN.java` (62), `.../HysteresisData.java` (151).
- Per-intruder alerting hysteresis in `.../DaidalusCore.java` (933 lines):
  `alerting_hysteresis_acs_` (line 68), used at lines 602, 728, 784.
- Parameters in `.../DaidalusParameters.java` (3779 lines): `hysteresis_time_`,
  `persistence_time_`, `bands_persistence_`, `persistence_preferred_*`,
  `alerting_m_`, `alerting_n_` (lines 152-160).
- C++ twins: `C++/src/BandsHysteresis.cpp` (493), `BandsMofN.cpp` (61),
  `HysteresisData.cpp` (132).

PVS `alerting.pvs` is stateless: `alerting(par, ucore)(traffic)` is a pure function of
one snapshot. Anything stateful (time-indexed filtering) would be a new
specification by this project, not a port, and must be labelled as such.

## 2. Dependency graph from what the repo has

```
HAVE                                         TARGET
Interval/EntryExit, Lookahead  --------------> los_and_cd (ConfDetector)  [M1]
WCVTaumod + WCV_taumod_interval_correct ----->   wcv_taumod_cd, detector_def
 (WellClearTaumod.lean)                              |
Alerting.lean (threshold, alertLevelRev) ---> alertor.pvs types, alerting.pvs  [M5]
ComputableTaumod (Rat detector) ------------> executable bands (optional)  [M6]
Vertical/Horizontal thresholds (thetaH) ----> cylinder_cd / cd3d (recovery)  [M4]
TCAS II (tau_mod, RA2D) -------------------->  TCAS_tables (recovery volume)  [M4]
(nothing yet) -------------------------------> int_bands, real_bands, mod_bands  [M1]
                                               kinematic_bands(+exist, combine)  [M2]
                                               trk/gs/vs bands, aviation kinematics  [M3]
                                               inst_bands, alt_bands  [M4]
```

Facts about the existing code that matter:

- `WCVTaumodDetection`/`WCV_taumod_detection_all_windows_correct` already give the
  characterization that `ConfDetector` demands (interval non-empty iff a warning time
  exists in `[B,T]`), so `wcv_taumod_cd` should be nearly free once the subtype is
  stated.
- `Alerting.lean` differs from PVS (documented in its header): it also alerts on a
  singleton warning where PVS `alertor_from_conf` requires `exit - entry > 0`, and
  forces alerting time `> 0`. Aligning it is part of M5.
- Existing detectors take relative state `(s, v)`; bands code works on ownship and
  traffic lists, so a relative-state adapter is needed.
- The bands layer needs the 3D cylinder detector `ACCoRD@cd3d` (for `cylinder_cd`,
  used by recovery); this repo has the vertical/horizontal pieces of ACCoRD only as
  far as WellClear needed them. `cd3d` is a new port.

## 3. Milestones

Named-lemma totals partition the 79 in `PVS/DAIDALUS`: M1 32 + M2 16 + M3 20 + M4 10 +
M5 1 = 79 (`alt_bands_range` counted in M4).

### M1. Band data layer and detector interface (32 named)
- Theories: `los_and_cd` (2), `int_bands` pure subset (11: `neg_intband_def{,2}`,
  `nat_bands_connected`, `length_remove_last_int`, `remove_last_int_def`,
  `append_intband_spec_{length,def,connected,nth}`, `first_los_step_range`,
  `CD_future_traj_def`), `real_bands` (13), `mod_bands` (6).
- Prerequisites: `List`/`Fin` indexing; `Int.ceil`/`Int.floor` (PVS `round` is
  `floor(r+1/2)`); `toIocMod` or an explicit `to2pi` for `band_mod_2pi_lb`. No analysis.
- Risks: PVS proof-carrying definitions (`nat_bands_rec` returns the subtype
  `Bands?(...)`, with a `MEASURE`); `ConfDetector` is a dependent subtype over a
  function space. Plan: separate data and invariant, prove the invariant afterwards.
- Done: all 32 compile with statements matching PVS hypotheses; `wcv_taumod_cd`
  proved to inhabit `ConfDetector`; `SOURCE_MAP.md` rows added with PVS line numbers;
  no `sorry`, no new axioms; repo's existing 91 count updates to 123 with the same
  counting rules.

### M2. Generic kinematic band search (16 named)
- Theories: `kinematic_bands` (5), `kinematic_bands_exist` (3), `combine_bands` (7),
  `int_bands.conflict_step_rew` (1).
- Prerequisites: abstract trajectory `traj : Nat/Real -> Vec3 x Vec3`, finite
  quantification over steps, `first_los_step`/`first_conflict_aircraft` recursion.
  Treat the `UseHCrit`/`UseVCrit` repulsive tests as abstract predicates here.
- Risks: statements have 5 to 8 hypotheses each and many `VAR`-bound universals in
  PVS; transcription errors are the main risk. Termination measures (`MEASURE max(...)`).
- Done: 16 lemmas; bands proved connected, strictly increasing, and exact w.r.t.
  `conflict_step`, for an arbitrary trajectory and any `LOS`/`CD` with `detector?`.

### M3. Kinematic track, ground-speed, vertical-speed bands (20 named + deps)
- Theories: `kinematic_trk_bands` (5), `kinematic_gs_bands` (4), `kinematic_vs_bands`
  (4), `int_bands` `linvel_def_*`/`linevel_def_2` (5) and the two repulsive-step lemmas
  `first_nonrepulsive_step_repulsive`, `first_nonvert_repul_step_vert_repul` (2).
- Library dependencies (not counted in the 79): `aviation@kinematics_turn` (19),
  `kinematics_gs_accel` (4), `kinematics_vs_accel` (5), `ACCoRD@repulsive_iterative`
  (10), `repulsive_vertical_it` (4), `vertical_los_crit_CA` (6), and whatever of
  `ACCoRD@repulsive` (19) and `horizontal` (71) those need. Direct counts only.
- Prerequisites: `Real.sin`/`cos`, closed-form constant-rate turn (`turnOmega`),
  quadratic gs/vs motion (`reals@quadratic`), `Real.Angle` or mod-2pi arithmetic.
- Risks: `turnOmega` is defined in `aviation`, not in `DAIDALUS`; the three
  hypotheses `turnOmega(so,vo,0,+-omega)=(so,vo)` and `step < pi` must be preserved
  verbatim. The PVS repulsive criteria are 2D/3D geometry with `Sign` machinery; the
  biggest unknown in the plan. Not floating point.
- Done: 13 band lemmas + 7 `int_bands` lemmas; the track-band theorem
  `kinematic_track_bands_def` is stated for the real `turnOmega`, not an abstract one.

### M4. Instantaneous bands, altitude bands, recovery (10 named + deps)
- Theories: `inst_bands` (3), `alt_bands` (6), `alt_bands_range` (1),
  `get_generic_bands.cyl_meas_prop` is in M5.
- Library dependencies: `aviation@vsLevelOut` (12), `ACCoRD@cd3d` (17) and its imports
  (`circle_criterion`, `cd_vertical`, `omega_2D`; `cd2d` uses `vect_analysis`
  continuity), `TCASII@TCAS_tables` (0 named lemmas).
- Prerequisites: Mathlib continuity/`IsCompact` only if `cd3d` proofs are ported
  rather than assumed; a decision (below) on whether `cd3d` is a port or a hypothesis.
- Risks: PVS `vect_analysis`/`analysis` constructs (`vect2_cont_dot`, `vect_cont_2D`,
  Heine) have Mathlib analogues (`Continuous`, `IsCompact`, `Metric`) but not
  one-to-one; PVS subtypes `nzreal`/`posreal` become hypotheses.
- Done: 10 lemmas; `cylinder_cd : ConfDetector` proved from `cd3d`.

### M5. Generic pipeline, recovery, region mapping, alertor (1 named + definitions)
- Theories: `get_generic_bands` (1), `get_kinematic_bands_util`, `get_kinematic_bands`,
  `kinematic_core`, `format_bands`, `time_to_violation`, `last_time_to_maneuver`,
  `get_resolution`, `ereal`, `alertor`, `alerting`.
- Prerequisites: structure types for `Parameters` (about 30 fields), `AlertTable`,
  `Region`; `ereal` as `Option`/`WithTop`/`EReal` (PVS `ereal` includes `NaN`).
- Risks: almost no lemmas, so a definitional port has little to check against. Define
  success by *derived* theorems tagged "not a NASA lemma": e.g. `alert_from_at_list`
  range bound (`below(length+1)`), monotonicity under table nesting, and agreement of
  `thresh_alertor_from_table` with `WCVTaumodDetection`. Fix `Alerting.lean`
  divergences (singleton, `alertingTime = 0`) or document them permanently.
- Done: `alerting` and `alertor` definitions type-check against the PVS shapes;
  recovery path (`get_recovery`, `recovery_region_map`) defined; every non-source
  theorem tagged as such in `SOURCE_MAP.md`.

### M6 (optional). Executable bands and hysteresis
- Executable `Rat`/`Nat` band generator for gs/vs/alt (no sin/cos), with a refinement
  theorem against M3/M4 definitions, mirroring `ComputableTaumod.lean`. Track bands
  need trigonometry; without exact rational turns, restrict to gs/vs/alt.
- Hysteresis: only after the project owner decides to specify beyond PVS. Source is
  `BandsHysteresis.java` and `HysteresisData.java`. Output is a new stateful
  specification (a function over a time-indexed history), with no NASA lemmas to
  match. Label it independent.
- Done (hysteresis): state machine specified from Java at the pinned SHA, with at
  least idempotence and M-of-N monotonicity proved, and no claim of PVS provenance.

## 4. First milestone in detail (M1)

Order within M1, with reasons:

1. **`los_and_cd`: `detector_def`, `first_occ_def`; definitions `ConfDetector`,
   `cd2los`, `cd2CD`, `cd2LOS`, `wcv_taumod_cd`.** The only theory in the chain that
   imports the already-ported `WCV_taumod`. Proves the repo's existing interval
   results plug into the bands interface, which de-risks everything downstream. The
   `ConfDetector` subtype obligation should follow from `WCV_taumod_detection_correct` plus
   the `B >= T` branches that PVS handles separately (`wcv_taumod_cd` lines 138-147).
2. **`real_bands`: all 13** (`scal_intband_def{,2}`, `add_realband_def`,
   `strictly_increasing_{scal,add_real}`, `remove_last_def`, `length_remove_last`,
   `cdr_/remove_last_strictly_increasing_real`, `append_realband_spec_{length,def,
   connected,nth}`). Pure list algebra over `RealBand`; no new math. Gives a working
   template for the PVS-list-to-Lean translation before the harder `IntBand` file.
3. **`int_bands` pure subset (11)**: `neg_intband_def{,2}`, `nat_bands_connected`,
   `length_remove_last_int`, `remove_last_int_def`, `append_intband_spec_*` (4),
   `first_los_step_range`, `CD_future_traj_def`. `CD_future_traj_def` is the first
   lemma in `int_bands` that consumes `detector?(LOS)(CD)` (the others are
   `conflict_step_rew` at line 514), so it is the template for later `CD`-based lemmas. Defer `linvel_*` (needs `aviation` motion), the two
   repulsive-step lemmas (needs `ACCoRD@repulsive`) and `conflict_step_rew` (needs both).
4. **`mod_bands` (6)**: `band_mod_2pi_lb`, `bands_below_*`, `bands_above_*`,
   `band_to_mod_width`. Last because `band_mod_2pi_lb` pulls in `to2pi`; do the
   other five first to separate list work from the angle-wrapping decision.

Pre-work for M1 (small, no lemmas): vendor the missing `PVS/DAIDALUS` files; decide
`Nat`-indexed `List` versus `Fin`-indexed `Array` (PVS `nth(L,i)` with `i:below(length(L))`);
decide whether `IntBand` bounds are `Int` (PVS: `lb,ub:int`) -- keep `Int`.

## 5. Out of reach for a specification port

These live only in the floating-point implementation (Java/C++ at the pinned SHA),
or are outside the PVS model, and a PVS-based port cannot establish them:

- IEEE-754 behaviour: rounding, overflow, NaN propagation, `almost_equals`-style
  tolerances in `Util`. PVS uses exact reals; `ereal` models infinities and NaN
  symbolically but not their arithmetic. Any statement relating Lean (or PVS)
  to the Java output needs an error analysis that NASA does not provide.
- Hysteresis, persistence, M-of-N (see 1.2(d)): in Java/C++ only. Also per-intruder
  state in hash maps keyed by aircraft id (`alerting_hysteresis_acs_`).
- Sensor uncertainty mitigation (`SUMData.java`, `WCV_TAUMOD_SUM.java`) and DTA
  (terminal-area) logic: not in PVS.
- Unit conversion and string handling, parameter file parsing/printing
  (`DaidalusParameters.java`, `DaidalusFileWalker.java`, `Detection3DParameterReader.java`).
- Caching in `get_kinematic_bands.pvs` (`CacheComp`) is specified but only as a
  value; performance behaviour is not.
- Equivalence of the Lean statements with the PVS ones is a manual review claim
  (`SOURCE_MAP.md` says so). The Lean kernel checks Lean statements only.

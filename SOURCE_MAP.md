# PVS-to-Lean correspondence

This is a manual review map. Lean checks the Lean theorem statements and proof terms; it does not certify that the PVS-to-Lean translation is correct.

## Pinned sources

- DAIDALUS: [`nasa/daidalus@1c7b58e5525d5cca91cbbf4a8b7337a488243769`](https://github.com/nasa/daidalus/tree/1c7b58e5525d5cca91cbbf4a8b7337a488243769).
- Imported definitions inspected at [`nasa/pvslib@d70ebfc8fcd562699aea4bcccbaf3d2c4d66796f`](https://github.com/nasa/pvslib/tree/d70ebfc8fcd562699aea4bcccbaf3d2c4d66796f). NASA's DAIDALUS README requests the development PVS library rather than an exact commit; this reference pin identifies the definitions used for this pilot's correspondence review.
- `upstream_manifest.json` records source snapshot hashes and reference-file blob identifiers.

## Types and conventions

| PVS | Lean representation |
| --- | --- |
| `real` | `ℝ` from mathlib. |
| `TCOA : nnreal` | `VerticalThresholds.time` with `time_nonneg : 0 ≤ time`. |
| `ZTHR : posreal` | `VerticalThresholds.altitude` with `altitude_pos : 0 < altitude`. |
| `B : nnreal`, `T > B` | `Lookahead.start`, `.finish`, `.start_nonneg`, and `.valid`. In particular, `.finish > 0` follows. |
| `Lookahead[B,T]` | A real `r` with `start ≤ r ∧ r ≤ finish`. Nonnegativity follows from `start_nonneg`. PVS's definition also requires `r : nnreal`; this is redundant under these bounds. |
| `bool`, Boolean equality, `IFF` | `Prop` and logical equivalence `↔`; this is a specification port, not a Boolean evaluator. |
| `nzreal` parameter `nzvz` | A real velocity with explicit hypothesis `hv : vz ≠ 0`. |
| Pair subtype `entry < exit` | `coaltEntryExit` returns a real pair; `coalt_entry_exit_lt` supplies the required strict-order proof under `hv`. |
| `EntryExit` | Record of real endpoints with proofs that both are in the lookahead window. Reversed endpoints encode emptiness. |
| `EmptyInterval`, `WholeInterval` | Endpoints `(finish,start)` and `(start,finish)`, respectively. |

## Definition correspondence

1. [`timevars.pvs:95`](https://github.com/nasa/daidalus/blob/1c7b58e5525d5cca91cbbf4a8b7337a488243769/PVS/WellClear/timevars.pvs#L95): `tcoa` is `-(sz/vz)` if `sz*vz < 0`, and `-1` otherwise. `timeToCoaltitude` preserves this branch and sentinel exactly.
2. [`vertical_WCV.pvs`](https://github.com/nasa/daidalus/blob/1c7b58e5525d5cca91cbbf4a8b7337a488243769/PVS/WellClear/vertical_WCV.pvs): `verticalWCV` preserves the disjunction `abs(sz) ≤ ZTHR` or a nonnegative time to coaltitude at most `TCOA`. `verticalWCVAt` substitutes `sz+r*vz`.
3. [`ACCoRD/vertical.pvs`](https://github.com/nasa/pvslib/blob/d70ebfc8fcd562699aea4bcccbaf3d2c4d66796f/ACCoRD/vertical.pvs): `thetaH` preserves `(eps*sign(vz)*height-sz)/vz`. The sign is written explicitly as `if vz < 0 then -1 else 1`, equivalent to PVS [`reals/sign.pvs`](https://github.com/nasa/pvslib/blob/d70ebfc8fcd562699aea4bcccbaf3d2c4d66796f/reals/sign.pvs). This preserves NASA's `sign(0)=1`, rather than mathlib's signum convention. The PVS domain excludes zero velocity; corresponding Lean theorems retain that exclusion.
4. [`ACCoRD/definitions.pvs`](https://github.com/nasa/pvslib/blob/d70ebfc8fcd562699aea4bcccbaf3d2c4d66796f/ACCoRD/definitions.pvs): `Entry=-1` and `Exit=1`. `coaltEntryExit` uses these values and the same active height `max ZTHR (abs(vz)*TCOA)` for entry.
5. `verticalInterval` retains all PVS cases: stationary inside/outside altitude threshold; moving interval wholly before/after lookahead; otherwise clip with `max(B,entry)` and `min(T,exit)`. The rejection comparisons remain strict, so touching intervals produce singletons.

## Named lemma correspondence

| Source file and line | Lean theorem | Assumptions preserved |
| --- | --- | --- |
| `vertical_WCV.pvs:59` | `Daidalus.vertical_WCV_symm` | Nonnegative time threshold, positive altitude threshold; arbitrary real altitude and velocity. |
| `vertical_WCV.pvs:62` | `Daidalus.vertical_WCV_rewrite` | Same threshold assumptions; zero velocity and the `-1` sentinel are included. |
| `vertical_WCV.pvs:74` | `Daidalus.coalt_entry_exit_def` | Nonzero velocity and an arbitrary real observation time, including negative times. |
| `vertical_WCV.pvs:87` | `Daidalus.vertical_WCV_interval_def` | Nonnegative window start, strictly later finish, and an observation time in the closed lookahead. |
| `EntryExit_interval.pvs:68` | `Daidalus.EntryExit.nonempty_def` | Both endpoints lie in the lookahead; the existential witness also lies there. |
| `EntryExit_interval.pvs:75` | `Daidalus.EntryExit.nonempty_subint` | Both intervals have bounded endpoints; inner interval nonempty and included in outer interval. |

The type-correctness obligation for strict entry/exit order is independently proved as `coalt_entry_exit_lt`. Endpoint membership obligations are proved in the Lean constructors. They are not counted as additional named source lemmas.

`vertical_detection_correct` is a derived Lean corollary, not an additional named PVS lemma port.

The optional PVS `midpoint` constructor is not included in this pilot.

## Horizontal foundation

`Daidalus/Horizontal.lean` covers nine named source lemmas about horizontal time variables and the pointwise TCPA warning predicate. The interval section below covers five further named lemmas. Together with the six vertical/interval lemmas and seven three-dimensional results, this foundation section accounts for 27 of the mapped results. The current total is given in the [coverage summary](#coverage-summary) at the end of this file.

### Horizontal types and definitions

- `Vect2` is represented as `Vec2 := ℝ × ℝ`. The inspected [`vectors/vectors_2D.pvs`](https://github.com/nasa/pvslib/blob/d70ebfc8fcd562699aea4bcccbaf3d2c4d66796f/vectors/vectors_2D.pvs) defines a two-real-coordinate record, componentwise addition/negation/scalar multiplication, `u*v = u.x*v.x+u.y*v.y`, and `sqv(v)=v*v`. These correspond to pair operations, `dot`, and `sqNorm`. PVS `sq(a)=a*a` corresponds to `a^2` in Lean.
- Source `horizontal_tca(s,v)=-(s*v)/sqv(v)` is `horizontalTCA`; source `timevars.tcpa` returns this for nonzero velocity and zero otherwise. Lean's `tcpa_eq_horizontalTCA` proves that its totalized formula agrees even at zero velocity. Any source statement requiring nonzero velocity or a nonzero dot product retains that requirement, or derives it from strict convergence.
- `TimeVar` becomes a `TimeVariable` structure with a function and the source constraint `0 < dot s v → f s v < 0`. `Symmetric` is the same universally quantified symmetry condition as `symmetric?`.
- `preLe` is exactly the source `pre_le?` condition. `preTimeVariable` and `timeVariableLE` preserve the source's positivity and restricted ordering on those states. The inclusion theorem retains both source pre-time-variable assumptions, although the independent Lean proof only needs one of them.
- `HorizontalThresholds` retains a nonnegative time threshold and strictly positive distance threshold. `horizontalWCV` preserves the squared-distance disjunction, closest-approach distance condition, and nonnegative bounded time-variable test.
- `horizontalWCVTCPA` specializes that generic predicate to TCPA. `horizontalWCVTCPA0` is **only** the specialization of `horizontal_WCV_tcpa0` imported by `horizontal_WCV_tcpa.pvs`, where `DMOD=HMD=DTHR`. The general `DMOD≠HMD` detector is ported separately; see [General unequal-threshold `tcpa0` interval](#general-unequal-threshold-tcpa0-interval).

### Additional named lemmas

| Source file and line | Lean theorem | Preserved condition |
| --- | --- | --- |
| `timevars.pvs:60` | `Daidalus.tcpa_symm` | All real two-dimensional positions and velocities, including zero velocity. |
| `timevars.pvs:69` | `Daidalus.max_tvar_symm` | Input satisfies the `TimeVar` subtype constraint. |
| `timevars.pvs:79` | `Daidalus.min_tvar_symm` | Same subtype constraint. |
| `timevars.pvs:87` | `Daidalus.tau_tca` | Strict convergence `dot s v < 0`, which implies both required nonzero denominators. |
| `horizontal_WCV.pvs:54` | `Daidalus.horizontal_WCV_symm` | The supplied time variable is symmetric. |
| `horizontal_WCV.pvs:68` | `Daidalus.horizontal_WCV_incl` | Both pre-time-variable constraints and the source's restricted ordering are retained. |
| `horizontal_WCV_tcpa.pvs:57` | `Daidalus.horizontal_WCV_tcpa_symm` | Valid TCPA/distance thresholds; all position/velocity pairs. |
| `horizontal_WCV_tcpa.pvs:80` | `Daidalus.horizontal_WCV_tcpa_rew` | Same thresholds; the rewritten outside-threshold branch requires strict convergence. |
| `horizontal_WCV_tcpa.pvs:77` | `Daidalus.horizontal_WCV_tcpa_eq` | The imported `tcpa0` specialization uses equal distance and miss-distance thresholds. |

### Subtype judgements, counted separately

| Source judgement | Lean proof location |
| --- | --- |
| `timevars.pvs:57`, `tcpa_timevar` | `tcpa_timevar` and `tcpaTimeVariable`. |
| `timevars.pvs:66`, `max_tvar_timevar` | The `diverging` field of `maxTimeVariable`. |
| `timevars.pvs:76`, `min_tvar_timevar` | The `diverging` field of `minTimeVariable`. |
| `horizontal_WCV_tcpa.pvs:51`, `tcpa_timevar` as `pre_timevar?` | `tcpa_pre_timevar`. |

The nonnegativity/zero-characterization of squared norm and the two-dimensional Cauchy–Schwarz inequality are independently proved supporting lemmas. They are not added to the named-source-lemma count.

## Horizontal TCPA interval

`Daidalus/HorizontalInterval.lean` translates the original `horizontal_WCV_tcpa_interval` algorithm, proves every endpoint's lookahead bounds, and proves exact membership for all states and all times in the closed lookahead. All seven named lemmas in `horizontal_WCV_tcpa.pvs` are now covered, together with its `tcpa_timevar` subtype judgement. The general unequal-threshold `horizontal_WCV_tcpa0` development is still outside scope.

### Imported root definitions and domains

- [`vectors/det_2D.pvs`](https://github.com/nasa/pvslib/blob/d70ebfc8fcd562699aea4bcccbaf3d2c4d66796f/vectors/det_2D.pvs) defines `det(s,v)=s.x*v.y-s.y*v.x`, preserved as `det`.
- [`ACCoRD/horizontal.pvs`](https://github.com/nasa/pvslib/blob/d70ebfc8fcd562699aea4bcccbaf3d2c4d66796f/ACCoRD/horizontal.pvs) defines `Delta=DTHR^2*sqv(v)-det(s,v)^2`, preserved as `horizontalDelta`.
- The same theory defines `Theta_D` through [`reals/quadratic_2b.pvs`](https://github.com/nasa/pvslib/blob/d70ebfc8fcd562699aea4bcccbaf3d2c4d66796f/reals/quadratic_2b.pvs): `root2b(a,b,c,eps)=(-b+eps*sqrt(b^2-a*c))/a`, with nonzero `a` and nonnegative discriminant. `horizontalDelta_equiv` proves the two discriminant expressions agree; `thetaD` preserves this root formula.
- PVS [`reals/sqrt.pvs`](https://github.com/nasa/pvslib/blob/d70ebfc8fcd562699aea4bcccbaf3d2c4d66796f/reals/sqrt.pvs) takes a nonnegative input and specifies a nonnegative root whose square is the input. `Real.sqrt` supplies that root. Its total extension to negative inputs and Lean's total division are not claimed as PVS behavior outside the source domains. The algorithm proof handles zero velocity before using roots and proves discriminant nonnegativity in all reachable root branches. Only `eps=-1` and `eps=1` are used for entry and exit.

### Algorithm and type correspondence

`horizontalTCPARawInterval` retains the source's branches in order: stationary inside, stationary outside, currently inside, diverging, excessive closest-approach distance, the two negative-discriminant cases, lower endpoint beyond lookahead, and the final clipped interval. `tcpALower` is the source's final `tmin` expression. Empty endpoints remain `(T,0)`; all comparisons deciding whether an intersection is empty remain strict.

`horizontalDelta_nonneg_iff` proves that, at nonzero velocity, the discriminant is nonnegative exactly when closest-approach squared distance is within the threshold. Consequently the negative-discriminant branches cannot be reached after the preceding distance test in this equal-threshold detector. They are preserved in the definition and eliminated by proof, rather than deleted or assumed impossible.

`PositiveHorizon := {T : ℝ // 0 < T}` represents the source's `T : posreal`. `Lookahead.fromZero T` represents `[0,T]`. `horizontal_TCPA_raw_bounds` proves both endpoint subtype obligations; `horizontalTCPAInterval` uses those proofs to construct the `EntryExit` record.

`horizontalTCPA0RawInterval` retains the imported equal-threshold `tcpa0` branches, including the two conditions simultaneously demanding miss distance greater than and at most the same threshold. The equality proof eliminates those contradictory conditions and proves equality of the complete endpoint records. It does not port the general unequal-threshold algorithm.

`HorizontalInterval`, `horizontalIntervalCorrect`, and `horizontalIntervalSound` retain the dependent return type and the universally quantified source predicates. Soundness includes the nonempty-interval condition, warning validity at both endpoints, exclusion outside the interval, and nonemptiness when any warning occurs in the lookahead.

### Additional named lemmas

| Source file and line | Lean theorem | Preserved conditions |
| --- | --- | --- |
| `horizontal_WCV_tcpa.pvs:91` | `Daidalus.horizontal_WCV_tcpa_interval_def` | Positive horizon; arbitrary real 2D state; observation time in `[0,T]`; all zero-speed and boundary cases included. |
| `horizontal_WCV_tcpa.pvs:87` | `Daidalus.horizontal_WCV_tcpa_interval_eq` | Positive horizon and the imported `DMOD=HMD=DTHR` specialization; equality of both bounded endpoints. |
| `horizontal_WCV_tcpa.pvs:98` | `Daidalus.horizontal_WCV_tcpa_interval_correct` | The exact generic correctness predicate for TCPA and the translated algorithm. |
| `horizontal_WCV_tcpa.pvs:101` | `Daidalus.horizontal_WCV_tcpa_interval_sound` | The exact generic soundness predicate for TCPA and the translated algorithm. |
| `horizontal_WCV.pvs:100` | `Daidalus.horizontal_interval_correct_is_sound` | Any valid source time variable and dependent horizontal interval function satisfying correctness. |

The unbounded interval characterization, quadratic/root algebra, endpoint subtype proofs, and `horizontal_detection_correct` existential corollary are supporting Lean results, counted separately from these five named source lemmas.

## Three-dimensional well-clear composition

`Daidalus/WellClear.lean` covers **all seven named results in `WCV.pvs`**, bringing the total to 27. These are generic source theorems, together with separately proved concrete TCPA instances. The interval-soundness theorem retains its weaker soundness-only premise and is not silently specialized to correct horizontal detectors.

### Vector, parameter, and predicate correspondence

The inspected [`vectors/vectors_3D.pvs`](https://github.com/nasa/pvslib/blob/d70ebfc8fcd562699aea4bcccbaf3d2c4d66796f/vectors/vectors_3D.pvs) defines `Vect3` as three real coordinates with componentwise addition, negation, and scalar multiplication. [`vectors/vect_3D_2D.pvs`](https://github.com/nasa/pvslib/blob/d70ebfc8fcd562699aea4bcccbaf3d2c4d66796f/vectors/vect_3D_2D.pvs) defines `vect2(s)=(s.x,s.y)` and installs the horizontal conversion used by `WCV.pvs`.

Lean uses `Vec3 := Vec2 × ℝ`: `s.1` is the horizontal projection and `s.2` is altitude. The product operations preserve all inspected coordinate formulas. `WellClearThresholds.horizontal` carries `TTHR,DTHR`; `.vertical` carries `TCOA,ZTHR`, with the same nonnegative time and positive distance assumptions. `WCV` is the exact conjunction of the two source predicates.

`WCVSymmetric`, `WCVInclusion`, and `WCVLocallyConvex` preserve the source predicates. Local convexity is written as the same exclusion of three ordered in-window times with warning/nonwarning/warning states. Inclusion retains the source's direction: `tvar2 <= tvar1` on the specified horizontal precondition implies `WCV(tvar1) -> WCV(tvar2)`.

### Interval algorithm and dependent types

`WCVInterval` computes `verticalInterval` and passes it to `assembleWCVInterval`, a factored translation of the original branches:

1. Vertical entry greater than exit returns the original window's empty interval.
2. Equal vertical endpoints with a horizontal warning at that exact absolute time return a singleton.
3. Equal vertical endpoints without that warning return an empty interval.
4. Positive vertical duration runs the supplied horizontal detector over `vexit-ventry`, starting at `vect2(s)+ventry*vect2(v)`, then adds `ventry` to both returned endpoints.

`EntryExit.positiveDuration` proves the supplied horizontal horizon is positive. `EntryExit.shiftInside` proves both shifted endpoints lie in the original `[B,T]` window. If the horizontal detector returns an empty interval, the reversed endpoints are shifted as in the source; they are not replaced by a different canonical empty encoding.

The combined correctness proof uses the source's `horizontal_interval_correct?` premise. The combined soundness proof is independent and uses only `horizontal_interval_sound?`. The generic helper `IntervalSoundFor` expands exactly to the source clauses: valid boundaries when nonempty, no warnings outside the interval, and nonemptiness whenever a warning exists in the lookahead.

### Detector domains and concrete TCPA instance

`WCVDetection` represents `B : nnreal` by `B : ℝ` plus `hB : 0 ≤ B`, and `T : posreal` by `PositiveHorizon`. It preserves all source branches: `B=T` tests the warning predicate at `B`; `B>T` returns false; `B<T` tests nonemptiness of `WCVInterval`. The named source theorem `WCV_detection_correct` retains `B<T` through `Lookahead`. The separate `WCV_detection_all_windows_correct` extends the existence equivalence to singleton and reversed windows and is not counted as another source result.

`WCVTCPA`, `WCVTCPAInterval`, and `WCVTCPADetection` select the previously proved horizontal TCPA algorithm. Their interval correctness, detection correctness, soundness, and local-convexity theorems discharge the generic horizontal premises. Thus the concrete three-dimensional result does not leave horizontal algorithm correctness as an unproved assumption.

### Named source results

| Source file and line | Lean theorem | Preserved assumptions |
| --- | --- | --- |
| `WCV.pvs:70` | `Daidalus.WCV_symmetric` | The horizontal time variable is symmetric; all original threshold constraints and arbitrary 3D states. |
| `WCV.pvs:74` | `Daidalus.WCV_inclusion_trans` | Two successive universally quantified warning inclusions. |
| `WCV.pvs:80` | `Daidalus.WCV_inclusion` | Both pre-time-variable constraints and the reversed restricted ordering. |
| `WCV.pvs:97` | `Daidalus.WCV_interval_sound` | Generic horizontal soundness only; `0 ≤ B < T`; arbitrary 3D state. |
| `WCV.pvs:110` | `Daidalus.WCV_interval_correct` | Generic horizontal correctness; `0 ≤ B < T`; observation time in `[B,T]`. |
| `WCV.pvs:124` | `Daidalus.WCV_detection_correct` | Generic horizontal correctness and `0 ≤ B < T`; existence quantifies over the same closed lookahead. |
| `WCV.pvs:130` | `Daidalus.WCV_locally_convex` | Existence of a horizontal interval function satisfying the source correctness predicate. |

The concrete TCPA instances, all-window detection extension, shifted-interval lemmas, and predicate-soundness helper results are additional Lean proofs and are not added to the seven-result source count.

## Horizontal and 3D modified-tau (`taumod`) well-clear detector

`Daidalus/HorizontalTaumod.lean` and `Daidalus/WellClearTaumod.lean` port NASA DAIDALUS's operational modified-tau (`taumod`) detector (RTCA DO-365 / FAA Detect-and-Avoid standard): all 9 named lemmas and 2 subtype judgements of `horizontal_WCV_taumod.pvs`, all 4 named theorems/lemmas of `WCV_taumod.pvs`, 7 supporting named lemmas from `TCASII/tcas_tau.pvs`, `TCASII/horizontal_RA.pvs`, and `TCASII/tcasra2d.pvs`, and `taumod_le_tcpa` from `WCV_inclusion.pvs` (21 additional named source results, bringing the mapped total from 27 to **48**).

### Definitions and domains

- [`reals/quadratic.pvs`](https://github.com/nasa/pvslib/blob/d70ebfc8fcd562699aea4bcccbaf3d2c4d66796f/reals/quadratic.pvs) defines `discr(a,b,c)=sq(b)-4*a*c` and `root(a,b,c,eps)=(-b+eps*sqrt(discr(a,b,c)))/(2*a)`, preserved as `discr` and `quadRoot`.
- `norm2 s := Real.sqrt (sqNorm s)` corresponds to `vectors/vectors_2D.norm`.
- `TCASII/tcas_tau.pvs` defines `tau_mod`, `tau_mod_def` (`(DTHR^2 - sqNorm s) / dot s v`), and `tau_current`, preserved as `tauMod`, `tauModDef`, and `tauCurrent`. All theorems using `tau_mod` or `tau_current` retain `dot s v ≠ 0` or strict convergence `dot s v < 0`.
- `horizontal_WCV_taumod.pvs:51` defines `taumod(s,v)` as `tau_mod_def(s,v)` when `s*v < 0` and `-1` otherwise; `taumod` preserves this branch and sentinel identically.
- `horizontalTaumodRawInterval` preserves all five branches of `horizontal_WCV_taumod_interval` in exact source order: stationary inside `(0, T)`, moving inside `(0, min T (thetaD 1))`, `0 ≤ dot s v ∨ discr a b c < 0` returning `(T, 0)`, `0 ≤ horizontalDelta ∧ quadRoot a b c (-1) ≤ T` returning `(max 0 (quadRoot a b c (-1)), min T (thetaD 1))`, and the final `else (T, 0)`. `horizontalTaumodInterval` attaches `horizontal_taumod_raw_bounds` to return `EntryExit (Lookahead.fromZero T)`.
- `horizontalTaumodIntervalRew` preserves the `RA2D_interval`-based formulation (`horizontal_WCV_taumod_interval_rew`), including the `Delta < 0` horizontal miss-distance filter that distinguishes DAIDALUS `WCV_taumod` from TCAS II `RA2D`.

### Named source results (`taumod` and TCASII support)

| Source file and line | Lean theorem | Preserved assumptions |
| --- | --- | --- |
| `TCASII/tcas_tau.pvs:79` | `Daidalus.tau_mod_eq` | Nonzero dot product `dot s v ≠ 0` (which implies `s ≠ 0`). |
| `TCASII/tcas_tau.pvs:86` | `Daidalus.tau_mod_current` | Nonzero relative dot product `dot (so - si) (vo - vi) ≠ 0`. |
| `TCASII/tcas_tau.pvs:89` | `Daidalus.tau_mod_tca` | Nonnegative `horizontalDelta` and strict convergence `dot s v < 0`. |
| `TCASII/tcas_tau.pvs:94` | `Daidalus.tau_mod_Theta_D` | Nonnegative `horizontalDelta`, `dot s v < 0`, `DTHR^2 ≤ sqNorm s`, `v ≠ 0`. |
| `TCASII/horizontal_RA.pvs:54` | `Daidalus.horizontal_RA_at_rewrite` | Nonnegative time `0 ≤ t`, arbitrary ownship/intruder 2D states. |
| `TCASII/tcasra2d.pvs:65` | `Daidalus.RA2D_interval_def` | `0 ≤ B ≤ T`, observation time `t ∈ [B, T]`, arbitrary 2D states. |
| `TCASII/tcasra2d.pvs:70` | `Daidalus.RA2D_entry_le_Theta` | All five source hypotheses retained (`0 < a`, `s·v < 0`, `0 ≤ discr`, `0 ≤ Delta`, `D^2 < sqNorm s`). |
| `horizontal_WCV_taumod.pvs:62` | `Daidalus.taumod_symm` | Valid thresholds; arbitrary 2D state. |
| `horizontal_WCV_taumod.pvs:68` | `Daidalus.horizontal_WCV_taumod_symm` | Valid thresholds; arbitrary 2D state. |
| `horizontal_WCV_taumod.pvs:71` | `Daidalus.horizontal_WCV_taumod_RA` | Arbitrary ownship/intruder 2D states; existential witness `t ≥ 0`. |
| `horizontal_WCV_taumod.pvs:76` | `Daidalus.horizontal_WCV_taumod_rew` | Valid thresholds; arbitrary 2D state; strict convergence in outside-threshold branch. |
| `horizontal_WCV_taumod.pvs:90` | `Daidalus.horizontal_WCV_taumod_interval_rew_def` | Positive horizon; observation time `t ∈ [0, T]`. |
| `horizontal_WCV_taumod.pvs:106` | `Daidalus.horizontal_WCV_taumod_interval_eq` | Positive horizon; exact pair equality of both endpoints across all states. |
| `horizontal_WCV_taumod.pvs:113` | `Daidalus.horizontal_WCV_taumod_interval_def` | Positive horizon; observation time `t ∈ [0, T]`; all stationary/boundary cases included. |
| `horizontal_WCV_taumod.pvs:118` | `Daidalus.horizontal_WCV_taumod_interval_correct` | Exact generic correctness predicate for `taumod` and `horizontalTaumodInterval`. |
| `horizontal_WCV_taumod.pvs:121` | `Daidalus.horizontal_WCV_taumod_interval_sound` | Exact generic soundness predicate for `taumod` and `horizontalTaumodInterval`. |
| `WCV_inclusion.pvs:48` | `Daidalus.taumod_le_tcpa` | Restricted ordering on `preLe` states. |
| `WCV_taumod.pvs:56` | `Daidalus.WCV_taumod_symmetric` | 3D symmetry for `WCVTaumod`. |
| `WCV_taumod.pvs:59` | `Daidalus.WCV_taumod_local_convexity` | 3D local convexity for `WCVTaumod`. |
| `WCV_taumod.pvs:65` | `Daidalus.WCV_taumod_interval_correct` | 3D exact interval membership over `w : Lookahead` (`0 ≤ B < T`). |
| `WCV_taumod.pvs:75` | `Daidalus.WCV_taumod_detection_correct` | 3D existential detection equivalence over `w : Lookahead` (`0 ≤ B < T`). |

### Subtype judgements and derived corollaries (counted separately)

| Source judgement / derived theorem | Lean proof location |
| --- | --- |
| `horizontal_WCV_taumod.pvs:56`, `taumod_timevar` | `taumod_timevar` and `taumodTimeVariable`. |
| `horizontal_WCV_taumod.pvs:59`, `taumod_pre_timevar` | `taumod_pre_timevar`. |
| `WCV_inclusion.pvs:58` (first conjunct), `WCV_inclusion?(tcpa, taumod)` | `WCV_tcpa_taumod_inclusion` (the second conjunct involves `tep`, not yet ported, so this is not counted as the full `WCV_tcpa_inclusion` lemma). |
| Concrete 3D soundness & all-window detection | `WCV_taumod_interval_sound`, `WCV_taumod_detection_all_windows_correct`, `horizontal_taumod_detection_correct`. |

## Time-to-entry-point (`tep`), range/range-rate (`safe_tau`), and full four-detector inclusion lattice

`Daidalus/HorizontalTep.lean`, `Daidalus/WellClearTep.lean`, `Daidalus/HorizontalTau.lean`, `Daidalus/WellClearTau.lean`, and `Daidalus/WellClearInclusion.lean` complete all four NASA DAIDALUS WellClear detectors (`safe_tau`, `tcpa`, `taumod`, `tep`) and all six named results of `WCV_inclusion.pvs`, adding **25** named source results (bringing the mapped total from 48 to **73**, plus four additional PVS subtype judgements for a total of 10).

### Definitions, soundness-only `safe_tau`, and universal non-convexity

- `horizontal_WCV_tep.pvs:56` defines `tep(s,v)` as `Theta_D[DTHR](s,v,-1)` when `s*v < 0 ∧ Delta[DTHR](s,v) ≥ 0` and `-1` otherwise; `tep` preserves this branch and sentinel identically. `horizontalTepRawInterval` preserves all five branches of `horizontal_WCV_tep_interval`.
- `horizontal_WCV_tau.pvs:52` defines `safe_tau(s,v)` as `tau(s,v)` when `s*v < 0` and `-1` otherwise; `safeTau` preserves this identically. `horizontalTauRawInterval` preserves all branches of `horizontal_WCV_tau_interval`, including its four-way combination of the quadratic `tau`-interval `[tauin, tauout]` and the proximity interval `[Din, Dout]`.
- Unlike `tcpa`, `taumod`, and `tep`, `WCV_tau` is **not locally convex** whenever `0 < p.horizontal.time`. `WCV_tau_not_locally_convex` proves this universally for every `TAU > 0` and `DTHR > 0` using an exact rational encounter (`d = (24/25) D`, `α = (1/3) TAU`, `V = d / α`, with warning/non-warning/warning at `t₁ = α`, `t₂ = (5/3) α`, `t₃ = 2 α`). NASA's `WCV_tau_non_symmetric` (`DTHR = 1 nmi = 1852 m`, `TAU = 30 s`) follows as a one-line corollary; NASA's three hardcoded trigonometric counterexample helper lemmas (`WCV_tau_cex_91`, `WCV_tau_cex_98`, `WCV_tau_cex_105`) are superseded by this stronger parametric proof and are not counted as ported results.
- `WCV_tau_interval_sound` exercises the weaker soundness-only 3D composition theorem `WCV_interval_sound`, and `WCV_tau_detection_correct` proves exact existential 3D detection directly from `IntervalSoundFor.nonempty_iff` without assuming local convexity or horizontal interval correctness.

### Named source results (`tep`, `safe_tau`, and `WCV_inclusion.pvs`)

| Source file and line | Lean theorem | Preserved assumptions |
| --- | --- | --- |
| `horizontal_WCV_tep.pvs:64` | `Daidalus.pre_Delta_ge_0` | `preLe p s v` implies `0 ≤ horizontalDelta p s v`. |
| `horizontal_WCV_tep.pvs:70` | `Daidalus.tep_symm` | Valid thresholds; arbitrary 2D state. |
| `horizontal_WCV_tep.pvs:76` | `Daidalus.horizontal_WCV_tep_symm` | Valid thresholds; arbitrary 2D state. |
| `horizontal_WCV_tep.pvs:87` | `Daidalus.horizontal_WCV_tep_eq` | Equivalence with `horizontalWCVTepDef`. |
| `horizontal_WCV_tep.pvs:90` | `Daidalus.horizontal_WCV_tep_rew` | Strict convergence outside `DTHR`. |
| `horizontal_WCV_tep.pvs:107` | `Daidalus.horizontal_WCV_tep_interval_def` | Positive horizon; observation time `t ∈ [0, T]`. |
| `horizontal_WCV_tep.pvs:114` | `Daidalus.horizontal_WCV_tep_interval_correct` | Generic horizontal interval correctness for `tep`. |
| `horizontal_WCV_tep.pvs:117` | `Daidalus.horizontal_WCV_tep_interval_sound` | Generic horizontal interval soundness for `tep`. |
| `WCV_tep.pvs:56` | `Daidalus.WCV_tep_symmetric` | 3D symmetry for `WCVTep`. |
| `WCV_tep.pvs:59` | `Daidalus.WCV_tep_local_convexity` | 3D local convexity for `WCVTep`. |
| `WCV_tep.pvs:65` | `Daidalus.WCV_tep_interval_correct` | 3D exact interval membership over `w : Lookahead`. |
| `WCV_tep.pvs:75` | `Daidalus.WCV_tep_detection_correct` | 3D existential detection equivalence over `w : Lookahead`. |
| `horizontal_WCV_tau.pvs:63` | `Daidalus.safe_tau_symm` | Arbitrary 2D state. |
| `horizontal_WCV_tau.pvs:69` | `Daidalus.horizontal_WCV_tau_symm` | Valid thresholds; arbitrary 2D state. |
| `horizontal_WCV_tau.pvs:72` | `Daidalus.horizontal_WCV_tau_rew` | Strict convergence outside `DTHR`. |
| `horizontal_WCV_tau.pvs:99` | `Daidalus.horizontal_WCV_tau_interval_sound` | Soundness-only horizontal interval guarantee for `safe_tau`. |
| `WCV_tau.pvs:56` | `Daidalus.WCV_tau_symmetric` | 3D symmetry for `WCVTau`. |
| `WCV_tau.pvs:91` | `Daidalus.WCV_tau_non_symmetric` | Non-convexity of `WCVTau` at `DTHR = 1852`, `TAU = 30` (via universal `WCV_tau_not_locally_convex`). |
| `WCV_tau.pvs:99` | `Daidalus.WCV_tau_interval_sound` | 3D soundness-only interval guarantee over `w : Lookahead`. |
| `WCV_tau.pvs:116` | `Daidalus.WCV_tau_detection_correct` | 3D exact existential detection over `w : Lookahead`, proved from soundness alone. |
| `WCV_inclusion.pvs:45` | `Daidalus.tcpa_le_tau` | `tcpa ≤ safe_tau` on `preLe` states. |
| `WCV_inclusion.pvs:51` | `Daidalus.tep_le_taumod` | `tep ≤ taumod` on `preLe` states. |
| `WCV_inclusion.pvs:54` | `Daidalus.WCV_taumod_inclusion` | `WCV_taumod ⊆ WCV_tep`. |
| `WCV_inclusion.pvs:57` | `Daidalus.WCV_tcpa_inclusion` | `WCV_tcpa ⊆ WCV_taumod` and `WCV_tcpa ⊆ WCV_tep`. |
| `WCV_inclusion.pvs:61` | `Daidalus.WCV_tau_inclusion` | `WCV_tau ⊆ WCV_tcpa`, `WCV_tau ⊆ WCV_taumod`, and `WCV_tau ⊆ WCV_tep`. |

### Additional subtype judgements and derived results (counted separately)

| Source judgement / derived theorem | Lean proof location |
| --- | --- |
| `horizontal_WCV_tep.pvs:61`, `tep_timevar` | `tep_timevar` and `tepTimeVariable`. |
| `horizontal_WCV_tep.pvs:67`, `tep_pre_timevar` | `tep_pre_timevar`. |
| `horizontal_WCV_tau.pvs:57`, `safe_tau_timevar` | `safe_tau_timevar` and `safeTauTimeVariable`. |
| `horizontal_WCV_tau.pvs:60`, `safe_tau_pre_timevar` | `safe_tau_pre_timevar`. |
| Universal `WCV_tau` non-convexity (`∀ TAU > 0`) | `WCV_tau_not_locally_convex`. |
| Soundness-to-detection lemma & all-window extensions | `IntervalSoundFor.nonempty_iff`, `WCV_tep_interval_sound`, `WCV_tep_detection_all_windows_correct`, `WCV_tau_detection_all_windows_correct`. |

## Shift, persistence, TCOA sensitivity, multi-level alerting, and computable `Rat` refinement

`Daidalus/HorizontalShift.lean`, `Daidalus/VerticalProps.lean`, and `Daidalus/WellClearProps.lean` add **18** further named NASA PVS results (bringing the mapped total from 73 to **91**): all five remaining shift/decreasing lemmas of `horizontal_WCV.pvs` (completing 100% of `horizontal_WCV.pvs`), all ten named lemmas of `vertical_WCV_props.pvs`, and all three named lemmas of `WCV_props.pvs`.

`Daidalus/Alerting.lean`, `Daidalus/ComputableCore.lean`, and `Daidalus/ComputableTaumod.lean` (and, later, the strict alerting and executable dispatch modules described below) add Lean-original threshold monotonicity, RTCA DO-365 multi-level threshold alerting (inspired by `PVS/DAIDALUS/DWC.pvs`, `alertor.pvs`, and `alerting.pvs`), and a zero-dependency executable exact-rational (`Rat`) decision procedure `wcvTaumodDetectQ` + `alertLevelQ` proved bidirectionally equivalent to the real-valued specification (`wcvTaumodDetectQ_iff`, `wcvTaumodDetectQ_iff_exists`, `alertLevelQ_eq`). These Lean-original theorems are not added to the 91-result PVS port count.

### Named source results (shift and TCOA sensitivity)

| Source file and line | Lean theorem | Preserved assumptions |
| --- | --- | --- |
| `horizontal_WCV.pvs:105` | `Daidalus.horizontal_decreasing` | Sound horizontal interval; `t ∈ [0, T]`, `T - t ≤ Tt`, `t ≤ entry`. |
| `horizontal_WCV.pvs:113` | `Daidalus.horizontal_shift` | Sound horizontal interval; `0 ≤ t₁ < t₂ ≤ T`, `t₁ ≤ entry`. |
| `horizontal_WCV.pvs:123` | `Daidalus.horizontal_correct_shift` | Correct horizontal interval; `0 ≤ t₁ < t₂ ≤ T`; both intervals nonempty. |
| `horizontal_WCV.pvs:133` | `Daidalus.horizontal_correct_shift2` | Correct horizontal interval; piecewise entry shift. |
| `horizontal_WCV.pvs:144` | `Daidalus.horizontal_correct_exit_shift` | Correct horizontal interval; piecewise exit shift. |
| `vertical_WCV_props.pvs:48` | `Daidalus.vertical_entry_tcoa_ge_0` | `0 ≤ tcoa₁ ≤ tcoa₂`; `w : Lookahead`. |
| `vertical_WCV_props.pvs:55` | `Daidalus.vertical_entry_tcoa_singleton` | `tcoa₁ ≤ tcoa₂`; outer interval singleton. |
| `vertical_WCV_props.pvs:63` | `Daidalus.Theta_H_ge2` | `zthr₁ ≤ zthr₂`; nonzero vertical speed `vz ≠ 0`. |
| `vertical_WCV_props.pvs:68` | `Daidalus.vertical_entry_tcoa_vz_eq_0` | `vz = 0`; entry difference is zero. |
| `vertical_WCV_props.pvs:76` | `Daidalus.vertical_entry_tcoa_leq_a` | `vz ≠ 0`, `theta₁ ≤ w.start`. |
| `vertical_WCV_props.pvs:85` | `Daidalus.vertical_entry_tcoa_leq_b` | `vz ≠ 0`, `w.start < theta₂`. |
| `vertical_WCV_props.pvs:95` | `Daidalus.vertical_entry_tcoa_leq_c` | `vz ≠ 0`, `theta₂ ≤ w.start < theta₁`. |
| `vertical_WCV_props.pvs:105` | `Daidalus.Theta_H_sub2` | `vz ≠ 0`; exact entry shift `(zthr₂ - zthr₁) / |vz|`. |
| `vertical_WCV_props.pvs:109` | `Daidalus.vertical_entry_tcoa_leq` | Full vertical TCOA entry-time shift bound for arbitrary `vz`. |
| `vertical_WCV_props.pvs:119` | `Daidalus.vertical_exit_tcoa_eq_0` | Vertical exit time is invariant under increasing `TCOA`. |
| `WCV_props.pvs:17` | `Daidalus.wcv_entry_tcoa_nonempty` | Correct horizontal interval; `tcoa₁ ≤ tcoa₂`; 3D entry-time monotonicity. |
| `WCV_props.pvs:28` | `Daidalus.wcv_entry_tcoa_leq_lem` | Auxiliary 3D TCOA entry-shift upper bound. |
| `WCV_props.pvs:42` | `Daidalus.wcv_entry_tcoa_leq` | Main 3D TCOA entry-shift upper bound for any correct horizontal detector. |

### Computable `Rat` refinement and alerting theorems (Lean extensions, counted separately)

| Lean theorem | Role |
| --- | --- |
| `Daidalus.WCV_taumod_mono`, `Daidalus.WCV_taumod_detection_mono` | Full 4-parameter monotonicity (`TTHR`, `DTHR`, `TCOA`, `ZTHR`) and lookahead-window monotonicity. |
| `Daidalus.alertLevel_three_tier_spec`, `Daidalus.alertLevel_eq_zero_iff` | Exact severity-level specification and nested-volume monotonicity for 3-tier RTCA DO-365 threshold alerting. |
| `Daidalus.quadRoot_neg_le_iff` | Exact sqrt-elimination identity: `quadRoot a b c (-1) ≤ H ↔ 0 ≤ 2*a*H + b ∨ a*H^2 + b*H + c ≤ 0`. |
| `Daidalus.wcvTaumodDetectQ_iff`, `Daidalus.wcvTaumodDetectQ_iff_exists` | Exact bidirectional refinement between zero-dependency computable `wcvTaumodDetectQ` over `Rat` and `WCVTaumodDetection` / `∃ t ∈ [B, T], WCVTaumod` over `ℝ`. |
| `Daidalus.alertLevelQ_eq` | Exact equality between computable `alertLevelQ` over `Rat` and real-valued `alertLevel` over `ℝ`. |

## General unequal-threshold `tcpa0` interval

`Daidalus/HorizontalTCPA0.lean` ports the general theory `horizontal_WCV_tcpa0[TCPA:nnreal,DMOD,HMD:posreal]`. Its parameters become `HorizontalTCPA0Params` with `tcpa_nonneg`, `dmod_pos` and `hmd_pos`. `horizontalWCVTCPA0General` preserves the predicate at `horizontal_WCV_tcpa0.pvs:59`. `horizontalTCPA0GeneralRawInterval` preserves all ten branches of the interval at `:66` in source order, including the branches whose conditions cannot hold together. `Delta[DMOD]` and `Theta_D[DMOD]` reuse `horizontalDelta` and `thetaD` at distance `DMOD`. The total Lean functions are evaluated only in branches where the PVS domain conditions (`v ≠ 0`, `Delta ≥ 0`) hold. `horizontal_TCPA0_general_raw_bounds` proves the `Lookahead[0,T]` subtype obligations. The proof assumes no ordering between `HMD` and `DMOD`.

| Source file and line | Lean theorem | Assumptions preserved |
| --- | --- | --- |
| `horizontal_WCV_tcpa0.pvs:88` | `Daidalus.horizontal_WCV_tcpa0_interval_def` | Exactly the PVS statement: arbitrary `s`, `v`; `T > 0`; `t ∈ [0,T]`; `TCPA ≥ 0`, `DMOD > 0`, `HMD > 0`. |

`horizontal_WCV_tcpa0_general_eq_specialized` is a Lean-original corollary. At `DMOD = HMD` the general predicate and interval coincide with the equal-threshold `horizontalWCVTCPA0` / `horizontalTCPA0Interval` and with the TCPA detector.

## Remaining TCAS II lemmas

`Daidalus/TcasTau.lean` and `Daidalus/TcasRA2D.lean` port the remaining named lemmas of `tcas_tau.pvs` and `tcasra2d.pvs`. Together with the seven ported earlier, this covers all 25 named lemmas in the vendored TCAS II theories.

- Theory parameters: `DMOD` is `p.distance` and `TAU` is `p.time` for `p : HorizontalThresholds`. `tcas_tau` has only the `DMOD` parameter, so its lemmas carry an unused `TAU`.
- PVS subtypes (`vi /= vo`, `Delta <= 0`, nonzero dot product) become explicit hypotheses. New definitions are total: division by zero gives zero, and `Real.sqrt` of a negative number gives zero. They are used only where the PVS domain conditions hold.
- `tcasra2d` declares `t : VAR Lookahead[B,T]`, so its local `horizontal_ra?` and `ra_tau?` and the quantifiers in its lemmas range over `[B,T]` (`horizontalRaExists`, `raTauExists`). With the unrestricted `horizontal_RA.horizontal_ra?`, `RA2D_def` would be false.
- Where a proof does not need the theory constraint `0 ≤ B ≤ T`, the Lean lemma omits it. Those statements are therefore slightly more general than the PVS.
- PVS `deriv_domain?` and `not_one_element?` (pvslib `analysis/deriv_domain_def.pvs`) are transcribed as `DerivDomain` and `NotOneElement`.
- The monotonicity lemmas keep the source's two-point form instead of Mathlib's `StrictAntiOn` / `StrictMonoOn`.

| Source file and line | Lean theorem | Assumptions preserved |
| --- | --- | --- |
| `tcas_tau.pvs:65` | `Daidalus.dot_at_neg_deriv_domain` | Arbitrary vectors; `DerivDomain` is the `analysis/deriv_domain_def.pvs` predicate. |
| `tcas_tau.pvs:67` | `Daidalus.dot_at_neg_not_one_element` | Arbitrary vectors; `NotOneElement` is the pvslib predicate. |
| `tcas_tau.pvs:111` | `Daidalus.tau_current_min_unbounded_def` | `vi ≠ vo`, `Delta ≤ 0`, `(s+tr*v)*v < 0`, `norm(s+tr*v) ≥ DMOD` (kept although unused by the proof). |
| `tcas_tau.pvs:116` | `Daidalus.tau_current_at_Delta_0` | `vi ≠ vo`, `Delta = 0`, `s*v < 0`, `r ∈ dot_at_neg?`. |
| `tcas_tau.pvs:125` | `Daidalus.nom_tau_dot_lt` | `vo - vi ≠ 0`, positive `p` (named `q` in Lean). |
| `tcas_tau.pvs:130` | `Daidalus.tau_current_min_unbounded_attained` | `vi ≠ vo`, `Delta < 0`. |
| `tcas_tau.pvs:136` | `Daidalus.tau_current_decreasing` | `vi ≠ vo`, `Delta < 0`, both times converging, `t1 < t2 ≤ tr`; two-point form kept (no `StrictAntiOn`). |
| `tcas_tau.pvs:144` | `Daidalus.tau_current_decreasing_Delta_nonneg` | `vi ≠ vo` (kept although unused), `Delta ≥ 0`, both times converging, `t1 < t2`. |
| `tcas_tau.pvs:149` | `Daidalus.tau_current_increasing` | `vi ≠ vo`, `Delta < 0`, both times converging, `tr ≤ t1 < t2`. |
| `tcasra2d.pvs:101` | `Daidalus.nom_tau_dot_lt2` | `t ∈ [B,T]`, positive `p`, `s*v < 0` (kept although unused), `(s+t*v)*v < 0`. |
| `tcasra2d.pvs:107` | `Daidalus.nominal_tau_def` | `B ≤ T`; `ra_tau?` ranges over `Lookahead[B,T]`. |
| `tcasra2d.pvs:121` | `Daidalus.min_tau_dot_lt` | `Delta < 0`; a converging `t ∈ [B,T]` exists. |
| `tcasra2d.pvs:124` | `Daidalus.nominal_tau_min` | `Delta < 0`; `t ∈ [B,T]` converging. |
| `tcasra2d.pvs:128` | `Daidalus.min_tau_Delta_nonneg` | `Delta ≥ 0`; `t ∈ [B,T]`. |
| `tcasra2d.pvs:132` | `Daidalus.min_tau_def` | `Delta < 0`, `B ≤ T`. |
| `tcasra2d.pvs:136` | `Daidalus.min_tau_def_B_dot_nonneg` | `(s+B*v)*v ≥ 0`, `B ≤ T`. |
| `tcasra2d.pvs:88` | `Daidalus.ra_tau_def` | `0 ≤ B`, `(s+B*v)*v < 0`; `T` arbitrary. |
| `tcasra2d.pvs:149` | `Daidalus.RA2D_def` | `0 ≤ B ≤ T`; `horizontal_ra?` is the theory-local, lookahead-restricted version. |

## Strict (PVS-faithful) threshold alerting

`Daidalus/AlertingStrict.lean` defines `threshAlertStrict cfg s v` as `entry < exit` for `WCVTaumodInterval` over `[0, alertingTime]`. This is PVS `alerting.pvs` `alertor_from_conf` / `thresh_alertor_from_table` (`ent_ex`2 - ent_ex`1 > 0`) applied to the detector `wcv_taumod_cd` from nasa/daidalus `PVS/DAIDALUS/los_and_cd.pvs` (not vendored; inspected at the pinned commit), which returns `WCV_taumod_interval` when `B < T`. `alertLevelStrict` follows `alert_from_at_list` over `reverse(levels)`.

Remaining differences from PVS:

- The ownship restriction `sqv(vect2(v)) > 0` is not modelled. It restricts the aircraft, not the predicate on relative states.
- The alerting time is strictly positive. With PVS `alerting_time = 0`, `wcv_taumod_cd` returns `(T,T)` or `(-1,-2)`, so the PVS alertor never alerts there and nothing is lost.
- Only threshold alerting is covered. Bands-based alerting is not.

These are Lean-original extensions and are not counted as named source results: `threshAlertStrict_iff_exists_two`, `threshAlert_of_strict`, `threshAlert_not_strict_example`, `threshAlertStrict_mono`, `alertLevelStrict_three_tier_spec`, `alertLevelStrict_le_alertLevel`. The computable versions `threshAlertStrictQ` and `alertLevelStrictQ` (`Daidalus/ComputableStrict.lean`, zero Mathlib) are proved exactly equal to the real definitions by `threshAlertStrictQ_iff` and `alertLevelStrictQ_eq` (`Daidalus/ComputableStrictSpec.lean`).

## Executable dispatch

`Daidalus/EvalCore.lean` (zero Mathlib) holds the post-parsing logic of `daidalus_eval` (`evalRats`, `parseLine`, `evalLine`). `Daidalus/EvalSpec.lean` proves the following:

- `evalRats_ok_valid`: an answer is produced only when `0 ≤ B`, `0 < T` and the four threshold sign conditions hold.
- `evalRats_valid_eq` and `evalRats_total`: on such inputs it never errors.
- `evalRats_ok_spec` and `evalLine_ok_spec`: its Boolean answer equals the real-valued `∃ t ∈ [B,T], WCVTaumod` statement.

`String.toInt?`, `toNat?` and `splitOn` are not verified, and neither is output printing. These are Lean-original and not counted.

## Coverage summary

110 named source results are mapped. All of them are listed in `scripts/Audit.lean`, in the README table, and in this file; `scripts/check_docs.py` checks that the three lists agree.

| Vendored theory group | Named lemmas | Mapped | Not mapped |
| --- | --- | --- | --- |
| `PVS/WellClear` (16 theories) | 88 | 85 | `WCV_tau_cex_91`, `WCV_tau_cex_98`, `WCV_tau_cex_105`: hardcoded counterexample helpers superseded by `WCV_tau_not_locally_convex` |
| `PVS/TCASII` (3 theories) | 25 | 25 | none |
| `PVS/DAIDALUS` (`alerting`, `alertor`, `DWC`) | 0 | 0 | none (definitions only) |

The counts are of single-line `LEMMA` / `THEOREM` / `COROLLARY` declarations in the vendored files. The vendored `PVS/DAIDALUS` folder holds 3 of the 26 theories at the pinned commit; [ROADMAP.md](ROADMAP.md) inventories the rest.


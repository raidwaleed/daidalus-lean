module

import Daidalus
import Mathlib.Tactic.NormNum.RealSqrt

/-! Independent expected intervals for the general `horizontal_WCV_tcpa0` detector with
unequal thresholds. Artificial values: TCPA = 5, DMOD = 10, HMD = 3 (or other pairs). -/

open Daidalus

private noncomputable def small : HorizontalTCPA0Params :=
  ⟨5, 10, 3, by norm_num, by norm_num, by norm_num⟩
private noncomputable def large : HorizontalTCPA0Params :=
  ⟨5, 10, 20, by norm_num, by norm_num, by norm_num⟩
private noncomputable def narrow : HorizontalTCPA0Params :=
  ⟨5, 3, 10, by norm_num, by norm_num, by norm_num⟩
private noncomputable def equal : HorizontalThresholds := ⟨5, 10, by norm_num, by norm_num⟩
private noncomputable def horizon : PositiveHorizon := ⟨20, by norm_num⟩

-- Head-on, HMD < DMOD: the miss distance 0 is within HMD, so the warning begins
-- TCPA = 5 before closest approach (t = 10) and ends when leaving DMOD (t = 11).
example : horizontalTCPA0GeneralRawInterval small 20 (100, 0) (-10, 0) = (5, 11) := by
  norm_num [horizontalTCPA0GeneralRawInterval, horizontalTCA, thetaD, horizontalDelta,
    HorizontalTCPA0Params.toThresholds, det, sqNorm, dot, small, smul_eq_mul]

-- Passing at distance 6 (> HMD = 3, <= DMOD = 10): only the DMOD circle matters,
-- entry t = 9.2 and exit t = 10.8. The equal-threshold detector would start at t = 5.
example : horizontalTCPA0GeneralRawInterval small 20 (100, 6) (-10, 0) = (46 / 5, 54 / 5) := by
  norm_num [horizontalTCPA0GeneralRawInterval, horizontalTCA, thetaD, horizontalDelta,
    HorizontalTCPA0Params.toThresholds, det, sqNorm, dot, small, smul_eq_mul]

example : horizontalTCPA0RawInterval equal 20 (100, 6) (-10, 0) = (5, 54 / 5) := by
  norm_num [horizontalTCPA0RawInterval, tcpALower, horizontalTCA, thetaD, horizontalDelta,
    det, sqNorm, dot, equal, smul_eq_mul]

-- Same geometry but the window ends at 9, before the DMOD entry at 9.2: empty.
example : horizontalTCPA0GeneralRawInterval small 9 (100, 6) (-10, 0) = (9, 0) := by
  norm_num [horizontalTCPA0GeneralRawInterval, horizontalTCA, thetaD, horizontalDelta,
    HorizontalTCPA0Params.toThresholds, det, sqNorm, dot, small, smul_eq_mul]

-- Grazing the DMOD circle (miss distance exactly 10, HMD = 3): a single instant t = 10.
example : horizontalTCPA0GeneralRawInterval small 20 (100, 10) (-10, 0) = (10, 10) := by
  norm_num [horizontalTCPA0GeneralRawInterval, horizontalTCA, thetaD, horizontalDelta,
    HorizontalTCPA0Params.toThresholds, det, sqNorm, dot, small, smul_eq_mul]

-- HMD > DMOD: miss distance 12 is outside DMOD = 10 but within HMD = 20, so the TCPA
-- window [tca - TCPA, tca] = [5, 10] applies (discriminant negative).
example : horizontalTCPA0GeneralRawInterval large 20 (100, 12) (-10, 0) = (5, 10) := by
  norm_num [horizontalTCPA0GeneralRawInterval, horizontalTCA, thetaD, horizontalDelta,
    HorizontalTCPA0Params.toThresholds, det, sqNorm, dot, large, smul_eq_mul]

-- Miss distance 12 exceeds HMD = 10 and DMOD = 3: no violation in the window.
example : horizontalTCPA0GeneralRawInterval narrow 20 (100, 12) (-10, 0) = (20, 0) := by
  norm_num [horizontalTCPA0GeneralRawInterval, horizontalTCA, thetaD, horizontalDelta,
    HorizontalTCPA0Params.toThresholds, det, sqNorm, dot, narrow, smul_eq_mul]

-- Diverging outside DMOD, and starting inside DMOD while leaving.
example : horizontalTCPA0GeneralRawInterval small 20 (50, 6) (10, 0) = (20, 0) := by
  norm_num [horizontalTCPA0GeneralRawInterval, horizontalTCA, sqNorm, dot, small, smul_eq_mul]

example : horizontalTCPA0GeneralRawInterval small 20 (0, 0) (10, 0) = (0, 1) := by
  norm_num [horizontalTCPA0GeneralRawInterval, thetaD, horizontalDelta,
    HorizontalTCPA0Params.toThresholds, det, sqNorm, dot, small]

-- Stationary inside / outside DMOD (HMD is irrelevant at zero speed).
example : horizontalTCPA0GeneralRawInterval small 20 (10, 0) 0 = (0, 20) := by
  norm_num [horizontalTCPA0GeneralRawInterval, sqNorm, dot, small]

example : horizontalTCPA0GeneralRawInterval large 20 (11, 0) 0 = (20, 0) := by
  norm_num [horizontalTCPA0GeneralRawInterval, sqNorm, dot, large]

-- The typed interval and the headline lemma at concrete times.
example : (horizontalTCPA0GeneralInterval small horizon (100, 0) (-10, 0)).entry = 5 ∧
    (horizontalTCPA0GeneralInterval small horizon (100, 0) (-10, 0)).exit = 11 := by
  norm_num [horizontalTCPA0GeneralInterval, horizontalTCPA0GeneralRawInterval, horizontalTCA,
    thetaD, horizontalDelta, HorizontalTCPA0Params.toThresholds, det, sqNorm, dot, small,
    horizon, smul_eq_mul]

example : horizontalWCVTCPA0General small ((100, 0) + (5 : ℝ) • (-10, 0)) (-10, 0) := by
  refine (horizontal_WCV_tcpa0_interval_def small horizon _ _ 5 ⟨by norm_num, by norm_num [horizon]⟩).mpr ?_
  norm_num [EntryExit.Mem, horizontalTCPA0GeneralInterval, horizontalTCPA0GeneralRawInterval,
    horizontalTCA, thetaD, horizontalDelta, HorizontalTCPA0Params.toThresholds, det, sqNorm,
    dot, small, horizon, smul_eq_mul]

example : ¬ horizontalWCVTCPA0General small ((100, 0) + (4 : ℝ) • (-10, 0)) (-10, 0) := by
  rw [horizontal_WCV_tcpa0_interval_def small horizon _ _ 4 ⟨by norm_num, by norm_num [horizon]⟩]
  norm_num [EntryExit.Mem, horizontalTCPA0GeneralInterval, horizontalTCPA0GeneralRawInterval,
    horizontalTCA, thetaD, horizontalDelta, HorizontalTCPA0Params.toThresholds, det, sqNorm,
    dot, small, horizon, smul_eq_mul]

-- Equal thresholds: the general detector is the specialized one.
example : horizontalTCPA0GeneralInterval (.ofThresholds equal) horizon (100, 0) (-10, 0) =
    horizontalTCPAInterval equal horizon (100, 0) (-10, 0) :=
  (horizontal_WCV_tcpa0_general_eq_specialized equal horizon _ _).2.2.2

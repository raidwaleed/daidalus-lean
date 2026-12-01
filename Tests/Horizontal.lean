module

import Daidalus
import Mathlib.Tactic.NormNum

/-!
Artificial thresholds: 5 time units and 10 distance units. Expected answers
are obtained from simple straight-line trajectories, including exact grazing.
-/

open Daidalus

private noncomputable def p : HorizontalThresholds := ⟨5, 10, by norm_num, by norm_num⟩
private noncomputable def zeroTime : HorizontalThresholds := ⟨0, 10, by norm_num, by norm_num⟩

-- Closest approach uses both coordinates and handles stationary and orthogonal motion.
example : tcpa (50, 0) (-10, 0) = 5 := by
  norm_num [tcpa_eq_horizontalTCA, horizontalTCA, dot, sqNorm]

example : tcpa (30, 40) (-3, -4) = 10 := by
  norm_num [tcpa_eq_horizontalTCA, horizontalTCA, dot, sqNorm]

example : tcpa (50, 0) 0 = 0 := by
  norm_num [tcpa_eq_horizontalTCA, horizontalTCA, dot]

example : tcpa (50, 0) (0, 3) = 0 := by
  norm_num [tcpa_eq_horizontalTCA, horizontalTCA, dot, sqNorm]

example : tcpa (50, 0) (10, 0) = -5 := by
  norm_num [tcpa_eq_horizontalTCA, horizontalTCA, dot, sqNorm]

-- The TCPA time threshold is inclusive; beyond it there is no warning.
example : horizontalWCVTCPA p (50, 0) (-10, 0) := by
  norm_num [horizontal_WCV_tcpa_rew, horizontalTCA, dot, sqNorm, p, smul_eq_mul]

example : ¬ horizontalWCVTCPA p (51, 0) (-10, 0) := by
  norm_num [horizontal_WCV_tcpa_rew, horizontalTCA, dot, sqNorm, p, smul_eq_mul]

-- A future closest approach exactly at the distance threshold is included.
example : horizontalWCVTCPA p (50, 10) (-10, 0) := by
  norm_num [horizontal_WCV_tcpa_rew, horizontalTCA, dot, sqNorm, p, smul_eq_mul]

example : ¬ horizontalWCVTCPA p (50, 11) (-10, 0) := by
  norm_num [horizontal_WCV_tcpa_rew, horizontalTCA, dot, sqNorm, p, smul_eq_mul]

-- Exchanging the aircraft negates position and velocity and preserves the warning.
example : horizontalWCVTCPA p (-50, -10) (10, 0) := by
  norm_num [horizontal_WCV_tcpa_rew, horizontalTCA, dot, sqNorm, p, smul_eq_mul]

-- Outside the distance threshold, diverging and tangential motion do not warn.
example : ¬ horizontalWCVTCPA p (50, 0) (10, 0) := by
  norm_num [horizontal_WCV_tcpa_rew, horizontalTCA, dot, sqNorm, p, smul_eq_mul]

example : ¬ horizontalWCVTCPA p (0, 11) (10, 0) := by
  norm_num [horizontal_WCV_tcpa_rew, horizontalTCA, dot, sqNorm, p, smul_eq_mul]

-- A current distance violation warns even when stationary or moving away.
example : horizontalWCVTCPA p (10, 0) 0 := by
  apply Or.inl
  norm_num [dot, sqNorm, p]

example : ¬ horizontalWCVTCPA p (11, 0) 0 := by
  norm_num [horizontal_WCV_tcpa_rew, horizontalTCA, dot, sqNorm, p]

example : horizontalWCVTCPA p (6, 8) (1000, 1000) := by
  apply Or.inl
  norm_num [dot, sqNorm, p]

-- A zero time threshold is admitted by the PVS parameter type.
example : ¬ horizontalWCVTCPA zeroTime (11, 0) (-10, 0) := by
  norm_num [horizontal_WCV_tcpa_rew, horizontalTCA, dot, sqNorm, zeroTime, smul_eq_mul]

example : horizontalWCVTCPA zeroTime (6, 8) 0 := by
  apply Or.inl
  norm_num [dot, sqNorm, zeroTime]

-- Compare the independent tcpa0 expression with the generic warning predicate.
example : horizontalWCVTCPA0 p (50, 10) (-10, 0) := by
  norm_num [horizontalWCVTCPA0, horizontalTCA, dot, sqNorm, p, smul_eq_mul]

example : ¬ horizontalWCVTCPA0 p (0, 11) (10, 0) := by
  norm_num [horizontalWCVTCPA0, horizontalTCA, dot, sqNorm, p, smul_eq_mul]

-- Tau differs from TCPA on a trajectory with a nonzero miss distance.
example : tau (30, 40) (-3, 0) = 250 / 9 := by
  norm_num [tau, sqNorm, dot]

example : horizontalTCA (30, 40) (-3, 0) < tau (30, 40) (-3, 0) := by
  norm_num [horizontalTCA, tau, sqNorm, dot]

-- Max/min symmetrization must also work for a valid nonsymmetric time variable.
private noncomputable def asymmetric : TimeVariable where
  toFun s v := if 0 < dot s v then -1 else s.1
  diverging s v h := by simp [h]

example : maxTimeVariable asymmetric (2, 0) (-1, 0) = 2 := by
  norm_num [maxTimeVariable, asymmetric, dot]

example : minTimeVariable asymmetric (2, 0) (-1, 0) = -2 := by
  norm_num [minTimeVariable, asymmetric, dot]

example : maxTimeVariable asymmetric (-2, 0) (1, 0) = 2 := by
  norm_num [maxTimeVariable, asymmetric, dot]

example : minTimeVariable asymmetric (-2, 0) (1, 0) = -2 := by
  norm_num [minTimeVariable, asymmetric, dot]

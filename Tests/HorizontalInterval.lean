module

import Daidalus
import Mathlib.Tactic.NormNum.RealSqrt

/-! Independent expected intervals for simple trajectories, with artificial
thresholds of 5 time units and 10 distance units. These exercise the literal
PVS branches, exact endpoints, tangencies, and an irrational exit time. -/

open Daidalus

private noncomputable def p : HorizontalThresholds := ⟨5, 10, by norm_num, by norm_num⟩
private noncomputable def zeroTime : HorizontalThresholds := ⟨0, 10, by norm_num, by norm_num⟩
private noncomputable def longTime : HorizontalThresholds := ⟨20, 10, by norm_num, by norm_num⟩
private noncomputable def horizon : PositiveHorizon := ⟨20, by norm_num⟩

example : horizontalDelta p (100, 0) (-10, 0) = 10000 := by
  norm_num [horizontalDelta, det, sqNorm, dot, p]

example : thetaD p (100, 0) (-10, 0) (-1) = 9 ∧
    thetaD p (100, 0) (-10, 0) 1 = 11 := by
  norm_num [thetaD, horizontalDelta, det, sqNorm, dot, p]

-- Closest approach is at t=10; the TCPA warning starts at t=5.
example : horizontalTCPARawInterval p 20 (100, 0) (-10, 0) = (5, 11) := by
  norm_num [horizontalTCPARawInterval, tcpALower, horizontalTCA, thetaD,
    horizontalDelta, det, sqNorm, dot, p, smul_eq_mul]

example : (horizontalTCPAInterval p horizon (100, 0) (-10, 0)).entry = 5 ∧
    (horizontalTCPAInterval p horizon (100, 0) (-10, 0)).exit = 11 := by
  norm_num [horizontalTCPAInterval, horizontalTCPARawInterval, tcpALower,
    horizontalTCA, thetaD, horizontalDelta, det, sqNorm, dot, p, horizon, smul_eq_mul]

-- A window touching entry at t=5 is a nonempty singleton; stopping at t=4 is empty.
example : horizontalTCPARawInterval p 5 (100, 0) (-10, 0) = (5, 5) := by
  norm_num [horizontalTCPARawInterval, tcpALower, horizontalTCA, thetaD,
    horizontalDelta, det, sqNorm, dot, p, smul_eq_mul]

example : horizontalTCPARawInterval p 4 (100, 0) (-10, 0) = (4, 0) := by
  norm_num [horizontalTCPARawInterval, tcpALower, horizontalTCA, thetaD,
    horizontalDelta, det, sqNorm, dot, p, smul_eq_mul]

example : horizontalTCPARawInterval p 7 (100, 0) (-10, 0) = (5, 7) := by
  norm_num [horizontalTCPARawInterval, tcpALower, horizontalTCA, thetaD,
    horizontalDelta, det, sqNorm, dot, p, smul_eq_mul]

-- Starting inside, or exactly on the boundary while moving out or in.
example : horizontalTCPARawInterval p 20 (0, 0) (10, 0) = (0, 1) := by
  norm_num [horizontalTCPARawInterval, thetaD, horizontalDelta, det, sqNorm, dot, p]

example : horizontalTCPARawInterval p 20 (10, 0) (10, 0) = (0, 0) := by
  norm_num [horizontalTCPARawInterval, thetaD, horizontalDelta, det, sqNorm, dot, p]

example : horizontalTCPARawInterval p 20 (10, 0) (-10, 0) = (0, 2) := by
  norm_num [horizontalTCPARawInterval, thetaD, horizontalDelta, det, sqNorm, dot, p]

example : horizontalTCPARawInterval p 20 (10, 0) 0 = (0, 20) := by
  norm_num [horizontalTCPARawInterval, sqNorm, dot, p]

example : horizontalTCPARawInterval p 20 (11, 0) 0 = (20, 0) := by
  norm_num [horizontalTCPARawInterval, sqNorm, dot, p]

example : horizontalTCPARawInterval p 20 (50, 0) (10, 0) = (20, 0) := by
  norm_num [horizontalTCPARawInterval, sqNorm, dot, p]

-- A miss outside the protected circle is rejected before the negative-discriminant branch.
example : horizontalTCPARawInterval p 20 (50, 11) (-10, 0) = (20, 0) := by
  norm_num [horizontalTCPARawInterval, horizontalTCA, sqNorm, dot, p, smul_eq_mul]

-- Exact grazing (Delta=0): the ordinary warning has width; TTHR=0 is a singleton.
example : horizontalTCPARawInterval p 20 (100, 10) (-10, 0) = (5, 10) := by
  norm_num [horizontalTCPARawInterval, tcpALower, horizontalTCA, thetaD,
    horizontalDelta, det, sqNorm, dot, p, smul_eq_mul]

example : horizontalTCPARawInterval zeroTime 20 (100, 10) (-10, 0) = (10, 10) := by
  norm_num [horizontalTCPARawInterval, tcpALower, horizontalTCA, thetaD,
    horizontalDelta, det, sqNorm, dot, zeroTime, smul_eq_mul]

example : horizontalTCPARawInterval zeroTime 20 (100, 0) (-10, 0) = (9, 11) := by
  norm_num [horizontalTCPARawInterval, tcpALower, horizontalTCA, thetaD,
    horizontalDelta, det, sqNorm, dot, zeroTime, smul_eq_mul]

example : horizontalTCPARawInterval zeroTime 9 (100, 0) (-10, 0) = (9, 9) := by
  norm_num [horizontalTCPARawInterval, tcpALower, horizontalTCA, thetaD,
    horizontalDelta, det, sqNorm, dot, zeroTime, smul_eq_mul]

example : horizontalTCPARawInterval longTime 20 (100, 0) (-10, 0) = (0, 11) := by
  norm_num [horizontalTCPARawInterval, tcpALower, horizontalTCA, thetaD,
    horizontalDelta, det, sqNorm, dot, longTime, smul_eq_mul]

-- A diagonal trajectory checks both coordinates in the quadratic calculation.
example : horizontalTCPARawInterval p 20 (30, 40) (-3, -4) = (5, 12) := by
  norm_num [horizontalTCPARawInterval, tcpALower, horizontalTCA, thetaD,
    horizontalDelta, det, sqNorm, dot, p, smul_eq_mul]

example : horizontalTCPA0RawInterval p 20 (100, 10) (-10, 0) = (5, 10) := by
  norm_num [horizontalTCPA0RawInterval, tcpALower, horizontalTCA, thetaD,
    horizontalDelta, det, sqNorm, dot, p, smul_eq_mul]

-- Retain the exact irrational exit time sqrt(75), without a numerical approximation.
example : horizontalTCPARawInterval p 20 (0, 5) (1, 0) = (0, Real.sqrt 75) := by
  have hr : Real.sqrt (75 : ℝ) ≤ 20 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  norm_num [horizontalTCPARawInterval, thetaD, horizontalDelta, det, sqNorm,
    dot, p, min_eq_right hr]

-- Membership must include entry/exit and exclude the immediately adjacent times.
example : ¬ (horizontalTCPAInterval p horizon (100, 0) (-10, 0)).Mem (49 / 10) := by
  norm_num [EntryExit.Mem, horizontalTCPAInterval, horizontalTCPARawInterval, tcpALower,
    horizontalTCA, thetaD, horizontalDelta, det, sqNorm, dot, p, horizon, smul_eq_mul]

example : (horizontalTCPAInterval p horizon (100, 0) (-10, 0)).Mem 5 := by
  norm_num [EntryExit.Mem, horizontalTCPAInterval, horizontalTCPARawInterval, tcpALower,
    horizontalTCA, thetaD, horizontalDelta, det, sqNorm, dot, p, horizon, smul_eq_mul]

example : (horizontalTCPAInterval p horizon (100, 0) (-10, 0)).Mem 11 := by
  norm_num [EntryExit.Mem, horizontalTCPAInterval, horizontalTCPARawInterval, tcpALower,
    horizontalTCA, thetaD, horizontalDelta, det, sqNorm, dot, p, horizon, smul_eq_mul]

example : ¬ (horizontalTCPAInterval p horizon (100, 0) (-10, 0)).Mem (111 / 10) := by
  norm_num [EntryExit.Mem, horizontalTCPAInterval, horizontalTCPARawInterval, tcpALower,
    horizontalTCA, thetaD, horizontalDelta, det, sqNorm, dot, p, horizon, smul_eq_mul]

module

import Daidalus
import Mathlib.Tactic.NormNum.RealSqrt

/-!
Independent expected intervals and predicates for the horizontal modified-tau (`taumod`)
detector. Exercises all PVS branches, strict inclusion over TCPA, the TCAS II `RA2D` vs
DAIDALUS HMD-filter divergence (`Delta < 0` with `discr ≥ 0`), exact irrational roots,
grazing, zero time threshold, and real RTCA DO-365 / FAA DAA parameters (`TAUMOD=35s`,
`DTHR=4000ft`).
-/

open Daidalus

private noncomputable def p : HorizontalThresholds := ⟨3, 20, by norm_num, by norm_num⟩
private noncomputable def pHmd : HorizontalThresholds := ⟨5, 10, by norm_num, by norm_num⟩
private noncomputable def zeroTime : HorizontalThresholds := ⟨0, 10, by norm_num, by norm_num⟩
private noncomputable def longTime : HorizontalThresholds := ⟨20, 20, by norm_num, by norm_num⟩
private noncomputable def do365 : HorizontalThresholds := ⟨35, 4000, by norm_num, by norm_num⟩
private noncomputable def horizon : PositiveHorizon := ⟨20, by norm_num⟩
private noncomputable def horizon300 : PositiveHorizon := ⟨300, by norm_num⟩

macro "taumod_numbers" : tactic => `(tactic|
  norm_num [horizontalTaumodInterval, horizontalTaumodRawInterval,
    horizontalTaumodIntervalRew, RA2DInterval, horizontalWCVTaumod, horizontalWCV,
    horizontalWCVTCPA, taumodTimeVariable, taumod, tauModDef, tauMod, tauCurrent,
    tcpaTimeVariable, tcpa_eq_horizontalTCA, horizontalTCA, horizontalRA, horizontalRAAt,
    taumodA, taumodB, taumodC, discr, quadRoot, thetaD, horizontalDelta, det,
    norm2, sqNorm, dot, EntryExit.Mem, EntryExit.Nonempty, Lookahead.fromZero,
    p, pHmd, zeroTime, longTime, do365, horizon, horizon300, smul_eq_mul])

-- Head-on trajectory with p = (TAUMOD=3, DTHR=20): discr = 500^2, entry = 6, exit = 12.
example : horizontalTaumodRawInterval p 20 (100, 0) (-10, 0) = (6, 12) := by
  taumod_numbers

example : (horizontalTaumodInterval p horizon (100, 0) (-10, 0)).entry = 6 ∧
    (horizontalTaumodInterval p horizon (100, 0) (-10, 0)).exit = 12 := by
  taumod_numbers

-- Strict inclusion witness: at t=6, taumod warns (taumod=3 ≤ 3) while tcpa does not (tcpa=4 > 3).
example : horizontalWCVTaumod p ((100, 0) + (6 : ℝ) • (-10, 0)) (-10, 0) ∧
    ¬ horizontalWCVTCPA p ((100, 0) + (6 : ℝ) • (-10, 0)) (-10, 0) := by
  taumod_numbers

-- Exact boundary membership and immediately adjacent non-membership.
example : ¬ (horizontalTaumodInterval p horizon (100, 0) (-10, 0)).Mem (59 / 10) := by
  taumod_numbers

example : (horizontalTaumodInterval p horizon (100, 0) (-10, 0)).Mem 6 := by
  taumod_numbers

example : (horizontalTaumodInterval p horizon (100, 0) (-10, 0)).Mem 12 := by
  taumod_numbers

example : ¬ (horizontalTaumodInterval p horizon (100, 0) (-10, 0)).Mem (121 / 10) := by
  taumod_numbers

-- Lookahead clipping at exact entry (singleton), before entry (empty), and mid-violation.
example : horizontalTaumodRawInterval p 6 (100, 0) (-10, 0) = (6, 6) := by
  taumod_numbers

example : horizontalTaumodRawInterval p 5 (100, 0) (-10, 0) = (5, 0) := by
  taumod_numbers

example : horizontalTaumodRawInterval p 9 (100, 0) (-10, 0) = (6, 9) := by
  taumod_numbers

-- Stationary inside, stationary outside, moving inside, boundary moving out/in, diverging.
example : horizontalTaumodRawInterval p 20 (20, 0) 0 = (0, 20) := by
  taumod_numbers

example : horizontalTaumodRawInterval p 20 (21, 0) 0 = (20, 0) := by
  taumod_numbers

example : horizontalTaumodRawInterval p 20 (0, 0) (10, 0) = (0, 2) := by
  taumod_numbers

example : horizontalTaumodRawInterval p 20 (20, 0) (10, 0) = (0, 0) := by
  taumod_numbers

example : horizontalTaumodRawInterval p 20 (20, 0) (-10, 0) = (0, 4) := by
  taumod_numbers

example : horizontalTaumodRawInterval p 20 (50, 0) (10, 0) = (20, 0) := by
  taumod_numbers

-- Orthogonal velocity (s*v = 0) outside DTHR returns empty.
example : horizontalTaumodRawInterval p 20 (0, 25) (10, 0) = (20, 0) := by
  taumod_numbers

-- TCAS II RA2D vs DAIDALUS HMD-filter divergence:
-- With TAUMOD=5, DTHR=10, s=(50,14), v=(-10,0):
-- HMD = 14 > 10 (Delta = -9600 < 0), yet discr = 460^2 > 0!
-- TCAS II RA2D triggers on [1/5, 24/5], while DAIDALUS taumod rejects it as empty (20, 0).
example : RA2DInterval pHmd 0 20 (50, 14) (-10, 0) 0 0 = (1 / 5, 24 / 5) := by
  taumod_numbers

example : horizontalTaumodRawInterval pHmd 20 (50, 14) (-10, 0) = (20, 0) := by
  taumod_numbers

-- Negative discriminant (both Delta < 0 and discr < 0): rejected by both RA2D and taumod.
example : horizontalTaumodRawInterval pHmd 20 (50, 30) (-10, 0) = (20, 0) := by
  taumod_numbers

-- Exact grazing (Delta = 0): with TAUMOD=5, entry is tca - TAUMOD = 5, exit is tca = 10.
example : horizontalTaumodRawInterval pHmd 20 (100, 10) (-10, 0) = (5, 10) := by
  taumod_numbers

-- Grazing with TAUMOD = 0 collapses to a singleton at tca = 10.
example : horizontalTaumodRawInterval zeroTime 20 (100, 10) (-10, 0) = (10, 10) := by
  taumod_numbers

-- TAUMOD = 0 reduces to pure horizontal proximity [Theta_D(-1), Theta_D(1)] = [9, 11].
example : horizontalTaumodRawInterval zeroTime 20 (100, 0) (-10, 0) = (9, 11) := by
  taumod_numbers

-- Large TAUMOD clips entry to 0.
example : horizontalTaumodRawInterval longTime 20 (100, 0) (-10, 0) = (0, 12) := by
  have hneg : -Real.sqrt (4160000 : ℝ) / 200 ≤ 0 := by
    have := Real.sqrt_nonneg (4160000 : ℝ)
    linarith
  have hle : -Real.sqrt (4160000 : ℝ) / 200 ≤ 20 := by linarith
  taumod_numbers
  simp [hle, max_eq_left hneg]

-- Diagonal trajectory checks both coordinates and symmetry under aircraft exchange.
example : horizontalTaumodRawInterval p 20 (60, 80) (-6, -8) = (6, 12) := by
  taumod_numbers

example : horizontalTaumodRawInterval p 20 (-60, -80) (6, 8) = (6, 12) := by
  taumod_numbers

-- Exact irrational quadratic entry root: with pHmd=(5,10), s=(100,0), v=(-10,0),
-- discr = 290000 = 10000 * 29, so entry = (15 - sqrt(29)) / 2 and exit = 11.
example : horizontalTaumodRawInterval pHmd 20 (100, 0) (-10, 0) =
    ((15 - Real.sqrt 29) / 2, 11) := by
  have hsqrt : Real.sqrt (290000 : ℝ) = 100 * Real.sqrt 29 := by
    rw [show (290000 : ℝ) = 100 ^ 2 * 29 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have hhi : Real.sqrt 29 < 6 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hnonneg : (0 : ℝ) ≤ (1500 + -(100 * Real.sqrt 29)) / 200 := by linarith
  have hle20 : (1500 + -(100 * Real.sqrt 29)) / 200 ≤ 20 := by
    have := Real.sqrt_nonneg (29 : ℝ)
    linarith
  taumod_numbers
  rw [hsqrt, ite_eq_left hle20, max_eq_right hnonneg]
  ext <;> ring

-- Real RTCA DO-365 / FAA DAA en-route thresholds (TAUMOD = 35 s, DTHR = 4000 ft):
-- Head-on at 200/3 ft/s closure from 10000 ft: Pythagorean triple (35, 120, 125) gives
-- exact entry = 70 s, exit = 210 s (vs TCPA entry = 90 s).
example : (horizontalTaumodInterval do365 horizon300 (10000, 0) (-200 / 3, 0)).entry = 70 ∧
    (horizontalTaumodInterval do365 horizon300 (10000, 0) (-200 / 3, 0)).exit = 210 := by
  taumod_numbers

example : horizontalWCVTaumod do365 ((10000, 0) + (70 : ℝ) • (-200 / 3, 0)) (-200 / 3, 0) ∧
    ¬ horizontalWCVTCPA do365 ((10000, 0) + (70 : ℝ) • (-200 / 3, 0)) (-200 / 3, 0) := by
  taumod_numbers

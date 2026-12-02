module

import Daidalus
import Mathlib.Tactic.NormNum.RealSqrt

/-!
Regression tests for:
1. Horizontal shift/persistence properties (`Daidalus.HorizontalShift`).
2. Vertical and 3D TCOA sensitivity bounds (`Daidalus.VerticalProps`, `Daidalus.WellClearProps`).
3. Multi-level RTCA DO-365 threshold alerting (`Daidalus.Alerting`).
4. Computable exact rational (`Rat`) decision procedure `wcvTaumodDetectQ` and
   multi-level alertor `alertLevelQ` (`Daidalus.ComputableCore`, `Daidalus.ComputableTaumod`).
-/

open Daidalus

private def do365Q : WellClearThresholdsQ :=
  ⟨⟨35, 4000, by decide, by decide⟩, ⟨0, 450, by decide, by decide⟩⟩

private def pSimpleQ : WellClearThresholdsQ :=
  ⟨⟨3, 20, by decide, by decide⟩, ⟨5, 10, by decide, by decide⟩⟩

private def pHmdQ : WellClearThresholdsQ :=
  ⟨⟨5, 10, by decide, by decide⟩, ⟨5, 10, by decide, by decide⟩⟩

private def do365PreventiveQ : AlertLevelConfigQ :=
  ⟨⟨⟨35, 4000, by decide, by decide⟩, ⟨0, 700, by decide, by decide⟩⟩, 75, by decide⟩

private def do365CorrectiveQ : AlertLevelConfigQ :=
  ⟨do365Q, 75, by decide⟩

private def do365WarningQ : AlertLevelConfigQ :=
  ⟨do365Q, 55, by decide⟩

private def do365AlertorQ : List AlertLevelConfigQ :=
  [do365PreventiveQ, do365CorrectiveQ, do365WarningQ]

macro "computable_numbers" : tactic => `(tactic|
  norm_num [alertLevelQ, alertLevelRevQ, threshAlertQ, wcvTaumodDetectQ,
    horizontalTaumodDetectQ, horizontalWCVTaumodBoolQ, verticalIntervalQ,
    coaltEntryExitQ, thetaHQ, verticalWCVBoolQ, timeToCoaltitudeQ,
    tauModDefQ, horizontalTCAQ, horizontalDeltaQ, advance2Q, detQ, sqNormQ,
    dotQ, absQ, do365Q, pSimpleQ, pHmdQ, do365PreventiveQ, do365CorrectiveQ,
    do365WarningQ, do365AlertorQ])

-- =========================================================================
-- 1. Computable exact rational (`Rat`) detector tests
-- =========================================================================

-- RTCA DO-365 En-Route Pythagorean encounter: horizontal [70, 210] s, vertical [105, 195] s.
example : wcvTaumodDetectQ do365Q 0 300 ((10000, 0), 1500) ((-200 / 3, 0), -10) = true := by
  computable_numbers

-- Window stopping strictly before vertical entry 105 s: no 3D violation.
example : wcvTaumodDetectQ do365Q 0 104 ((10000, 0), 1500) ((-200 / 3, 0), -10) = false := by
  computable_numbers

-- Exact touching boundary at t = 105 s (both window [0, 105] and point window [105, 105]).
example : wcvTaumodDetectQ do365Q 0 105 ((10000, 0), 1500) ((-200 / 3, 0), -10) = true := by
  computable_numbers

example : wcvTaumodDetectQ do365Q 105 105 ((10000, 0), 1500) ((-200 / 3, 0), -10) = true := by
  computable_numbers

-- Co-altitude DO-365 encounter: horizontal entry at 70 s, none before 70 s.
example : wcvTaumodDetectQ do365Q 0 70 ((10000, 0), 0) ((-200 / 3, 0), 0) = true := by
  computable_numbers

example : wcvTaumodDetectQ do365Q 0 (69999 / 1000) ((10000, 0), 0) ((-200 / 3, 0), 0) = false := by
  computable_numbers

-- Vertically separated above ZTHR = 450 ft: no alert.
example : wcvTaumodDetectQ do365Q 0 300 ((10000, 0), 451) ((-200 / 3, 0), 0) = false := by
  computable_numbers

-- Exact irrational root boundary resolved purely over ℚ (NO Real.sqrt!):
-- For pHmdQ=(5,10), s=(100,0), v=(-10,0), exact entry is (15 - √29)/2 ≈ 4.807417596...
-- 4807/1000 < entry (false), while 4808/1000 > entry (true)!
example : wcvTaumodDetectQ pHmdQ 0 (4807 / 1000) ((100, 0), 0) ((-10, 0), 0) = false := by
  computable_numbers

example : wcvTaumodDetectQ pHmdQ 0 (4808 / 1000) ((100, 0), 0) ((-10, 0), 0) = true := by
  computable_numbers

-- TCAS II RA2D vs DAIDALUS HMD-filter divergence (Delta = -9600 < 0, discr = 460^2 > 0):
-- Computable detector correctly rejects it!
example : wcvTaumodDetectQ pHmdQ 0 20 ((50, 14), 0) ((-10, 0), 0) = false := by
  computable_numbers

-- Grazing trajectory (Delta = 0), stationary inside/outside, diverging, reversed window.
example : wcvTaumodDetectQ pHmdQ 0 20 ((100, 10), 0) ((-10, 0), 0) = true := by
  computable_numbers

example : wcvTaumodDetectQ pHmdQ 0 4 ((100, 10), 0) ((-10, 0), 0) = false := by
  computable_numbers

example : wcvTaumodDetectQ pHmdQ 0 5 ((100, 10), 0) ((-10, 0), 0) = true := by
  computable_numbers

example : wcvTaumodDetectQ pSimpleQ 0 20 ((20, 0), 10) ((0, 0), 0) = true := by
  computable_numbers

example : wcvTaumodDetectQ pSimpleQ 0 20 ((21, 0), 10) ((0, 0), 0) = false := by
  computable_numbers

example : wcvTaumodDetectQ pSimpleQ 0 20 ((50, 0), 0) ((10, 0), 0) = false := by
  computable_numbers

example : wcvTaumodDetectQ pSimpleQ 21 20 ((100, 0), 100) ((-10, 0), -10) = false := by
  computable_numbers

-- Disjoint 3D intervals (horizontal [6, 12] vs vertical [15, 20]): false.
example : wcvTaumodDetectQ pSimpleQ 0 20 ((100, 0), 200) ((-10, 0), -10) = false := by
  computable_numbers

-- =========================================================================
-- 2. Computable 3-tier RTCA DO-365 alertor (Preventive / Corrective / Warning)
-- =========================================================================

-- Level 0 (None): horizontal entry at 70 s, vertical separation 800 ft (> 700 ft).
example : alertLevelQ do365AlertorQ ((10000, 0), 800) ((-200 / 3, 0), 0) = 0 := by
  computable_numbers

-- Level 1 (Preventive): horizontal entry at 70 s ≤ 75 s, vertical separation 600 ft ∈ (450, 700].
example : alertLevelQ do365AlertorQ ((10000, 0), 600) ((-200 / 3, 0), 0) = 1 := by
  computable_numbers

-- Level 2 (Corrective): horizontal entry at 70 s ∈ (55, 75], co-altitude (0 ≤ 450 ft).
example : alertLevelQ do365AlertorQ ((10000, 0), 0) ((-200 / 3, 0), 0) = 2 := by
  computable_numbers

-- Level 3 (Warning): starting 20 s later, horizontal entry at 50 s ≤ 55 s, co-altitude.
example : alertLevelQ do365AlertorQ ((26000 / 3, 0), 0) ((-200 / 3, 0), 0) = 3 := by
  computable_numbers

-- Verify the nested sub-volume obligations hold for the real-valued coercion of do365AlertorQ!
example : do365WarningQ.toReal.SubVolume do365CorrectiveQ.toReal ∧
    do365CorrectiveQ.toReal.SubVolume do365PreventiveQ.toReal := by
  refine ⟨⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩, ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩⟩ <;>
    norm_num [AlertLevelConfigQ.toReal, WellClearThresholdsQ.toReal,
      HorizontalThresholdsQ.toReal, VerticalThresholdsQ.toReal,
      do365WarningQ, do365CorrectiveQ, do365PreventiveQ, do365Q]

-- Verify real-valued `alertLevel` agrees with computable `alertLevelQ` via `alertLevelQ_eq`!
example : alertLevel (do365AlertorQ.map AlertLevelConfigQ.toReal)
    (Vec3Q.toReal ((10000, 0), 0)) (Vec3Q.toReal ((-200 / 3, 0), 0)) = 2 := by
  rw [← alertLevelQ_eq]
  computable_numbers

-- =========================================================================
-- 3. `WCV_props` TCOA sensitivity bound concrete witness
-- =========================================================================

-- Increasing TCOA from 0 to 5 on sz=100, vz=-10, ZTHR=10 shifts entry from 9 to 5 (delta = 4),
-- matching the exact NASA bound (max(10, 50) - max(10, 0)) / 10 = 4!
example :
    let w : Lookahead := ⟨0, 20, by norm_num, by norm_num⟩
    let i₁ := verticalInterval ⟨0, 10, by norm_num, by norm_num⟩ w 100 (-10)
    let i₂ := verticalInterval ⟨5, 10, by norm_num, by norm_num⟩ w 100 (-10)
    i₁.entry - i₂.entry = (max (10 : ℝ) (|(-10 : ℝ)| * 5) - max 10 (|(-10 : ℝ)| * 0)) / |(-10 : ℝ)| := by
  norm_num [verticalInterval, coaltEntryExit, thetaH]

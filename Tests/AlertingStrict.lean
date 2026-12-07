module

import Daidalus
import Mathlib.Tactic.NormNum.RealSqrt

/-!
Regression tests for strict (positive-duration) threshold alerting, matching PVS
`alertor_from_conf` (`ent_ex`2 - ent_ex`1 > 0`):
`threshAlertStrict` / `alertLevelStrict` (`Daidalus.AlertingStrict`) and the computable exact
rational versions `threshAlertStrictQ` / `alertLevelStrictQ` (`Daidalus.ComputableStrict`,
refinement in `Daidalus.ComputableStrictSpec`).
-/

open Daidalus

private def do365Q : WellClearThresholdsQ :=
  ⟨⟨35, 4000, by decide, by decide⟩, ⟨0, 450, by decide, by decide⟩⟩

private def do365PreventiveVQ : WellClearThresholdsQ :=
  ⟨⟨35, 4000, by decide, by decide⟩, ⟨0, 700, by decide, by decide⟩⟩

/-- `TTHR = 0`, so a tangent horizontal pass has a degenerate (single-instant) warning. -/
private def tangentQ : WellClearThresholdsQ :=
  ⟨⟨0, 4000, by decide, by decide⟩, ⟨0, 450, by decide, by decide⟩⟩

private def alertQ (p : WellClearThresholdsQ) (T : ℚ) (h : 0 < T := by decide) :
    AlertLevelConfigQ := ⟨p, T, h⟩

macro "strict_numbers" : tactic => `(tactic|
  norm_num [alertLevelQ, alertLevelRevQ, threshAlertQ, wcvTaumodDetectQ,
    horizontalTaumodDetectQ, horizontalWCVTaumodBoolQ, verticalIntervalQ,
    coaltEntryExitQ, thetaHQ, verticalWCVBoolQ, timeToCoaltitudeQ,
    tauModDefQ, horizontalTCAQ, horizontalDeltaQ, advance2Q, detQ, sqNormQ,
    dotQ, absQ, alertLevelStrictQ, alertLevelStrictRevQ, threshAlertStrictQ,
    wcvTaumodStrictQ, horizontalTaumodStrictQ, alertQ, do365Q, do365PreventiveVQ,
    tangentQ])

-- RTCA DO-365 Pythagorean encounter: horizontal [70, 210] s, vertical [105, 195] s.
private def s₀ : Vec3Q := ((10000, 0), 1500)
private def v₀ : Vec3Q := ((-200 / 3, 0), -10)

-- =========================================================================
-- 1. A positive-duration conflict alerts under both predicates.
-- =========================================================================

example : threshAlertQ (alertQ do365Q 300) s₀ v₀ = true := by
  simp only [s₀, v₀]; strict_numbers

example : threshAlertStrictQ (alertQ do365Q 300) s₀ v₀ = true := by
  simp only [s₀, v₀]; strict_numbers

-- Window [0, 106] overlaps the conflict interval [105, 106] with positive duration.
example : threshAlertQ (alertQ do365Q 106) s₀ v₀ = true := by
  simp only [s₀, v₀]; strict_numbers

example : threshAlertStrictQ (alertQ do365Q 106) s₀ v₀ = true := by
  simp only [s₀, v₀]; strict_numbers

-- =========================================================================
-- 2. A singleton warning alerts under `threshAlert` but not `threshAlertStrict`.
-- =========================================================================

-- Window [0, 105] touches the conflict interval [105, 195] only at t = 105.
example : threshAlertQ (alertQ do365Q 105) s₀ v₀ = true := by
  simp only [s₀, v₀]; strict_numbers

example : threshAlertStrictQ (alertQ do365Q 105) s₀ v₀ = false := by
  simp only [s₀, v₀]; strict_numbers

-- Co-located horizontally, exactly on the ZTHR boundary at t = 0 and descending away.
example : threshAlertQ (alertQ do365Q 60) ((0, 0), -450) ((0, 0), -1) = true := by
  strict_numbers

example : threshAlertStrictQ (alertQ do365Q 60) ((0, 0), -450) ((0, 0), -1) = false := by
  strict_numbers

-- Exactly on the DTHR circle and moving away horizontally (single warning instant t = 0).
example : threshAlertQ (alertQ do365Q 60) ((4000, 0), 0) ((1, 0), 0) = true := by
  strict_numbers

example : threshAlertStrictQ (alertQ do365Q 60) ((4000, 0), 0) ((1, 0), 0) = false := by
  strict_numbers

-- Tangent horizontal pass (`TTHR = 0`, discriminant zero): a single warning instant.
example : threshAlertQ (alertQ tangentQ 300) ((-1000, 4000), 0) ((10, 0), 0) = true := by
  strict_numbers

example : threshAlertStrictQ (alertQ tangentQ 300) ((-1000, 4000), 0) ((10, 0), 0) = false := by
  strict_numbers

-- Just inside the circle the pass has positive duration.
example : threshAlertStrictQ (alertQ tangentQ 300) ((-1000, 3999), 0) ((10, 0), 0) = true := by
  strict_numbers

-- The real-valued statement of the same phenomenon, proved for the real definitions.
example : threshAlert strictExampleConfig ((0, 0), -450) ((0, 0), -1) ∧
    ¬ threshAlertStrict strictExampleConfig ((0, 0), -450) ((0, 0), -1) :=
  threshAlert_not_strict_example

-- Exact refinement of the computable strict detector, instantiated.
example : ¬ threshAlertStrict (alertQ do365Q 105).toReal s₀.toReal v₀.toReal := by
  rw [← threshAlertStrictQ_iff]
  simp only [s₀, v₀]
  strict_numbers

-- =========================================================================
-- 3. Three-tier `alertLevelStrict` (Preventive, Corrective, Warning).
-- =========================================================================

-- The corrective level (window [0, 105]) only touches the conflict at t = 105, so the
-- nonstrict alertor reports level 2 while the strict alertor reports only level 1.
example : alertLevelQ [alertQ do365PreventiveVQ 90, alertQ do365Q 105, alertQ do365Q 104]
    s₀ v₀ = 2 := by
  simp only [s₀, v₀]; strict_numbers

example : alertLevelStrictQ [alertQ do365PreventiveVQ 90, alertQ do365Q 105, alertQ do365Q 104]
    s₀ v₀ = 1 := by
  simp only [s₀, v₀]; strict_numbers

-- Longer alerting times give positive-duration conflicts at all three levels.
example : alertLevelStrictQ [alertQ do365PreventiveVQ 90, alertQ do365Q 120, alertQ do365Q 150]
    s₀ v₀ = 3 := by
  simp only [s₀, v₀]; strict_numbers

-- Exact refinement for the multi-level alertor, instantiated.
example :
    alertLevelStrict
      ([alertQ do365PreventiveVQ 90, alertQ do365Q 105, alertQ do365Q 104].map
        AlertLevelConfigQ.toReal) s₀.toReal v₀.toReal = 1 := by
  rw [← alertLevelStrictQ_eq]
  simp only [s₀, v₀]
  strict_numbers

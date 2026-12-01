module

import Daidalus
import Mathlib.Tactic.NormNum

/-!
Concrete regression examples, using artificial thresholds (5 time units, 10 altitude units).
Expected answers are calculated independently: at sz=100, vz=-10, the coaltitude
warning starts at t=5 and the aircraft leaves the altitude threshold at t=11.
-/

open Daidalus

private noncomputable def p : VerticalThresholds := ⟨5, 10, by norm_num, by norm_num⟩
private noncomputable def w : Lookahead := ⟨0, 20, by norm_num, by norm_num⟩
private noncomputable def untilEntry : Lookahead := ⟨0, 5, by norm_num, by norm_num⟩
private noncomputable def fromExit : Lookahead := ⟨11, 20, by norm_num, by norm_num⟩
private noncomputable def beforeEntry : Lookahead := ⟨0, 4, by norm_num, by norm_num⟩
private noncomputable def afterExit : Lookahead := ⟨12, 20, by norm_num, by norm_num⟩
private noncomputable def insideWarning : Lookahead := ⟨6, 9, by norm_num, by norm_num⟩
private noncomputable def zeroTime : VerticalThresholds := ⟨0, 10, by norm_num, by norm_num⟩

-- Stationary aircraft: the altitude boundary is included.
example : verticalWCV p 10 0 := by
  norm_num [verticalWCV_zero_velocity, p]

example : ¬ verticalWCV p 11 0 := by
  norm_num [verticalWCV_zero_velocity, p]

-- Convergence threshold included; diverging and distant converging states excluded.
example : verticalWCV p 50 (-10) := by
  norm_num [verticalWCV, timeToCoaltitude, p]

example : ¬ verticalWCV p 100 (-10) := by
  norm_num [verticalWCV, timeToCoaltitude, p]

example : ¬ verticalWCV p 50 10 := by
  norm_num [verticalWCV, timeToCoaltitude, p]

example : verticalWCV p 0 10 := by
  norm_num [verticalWCV, timeToCoaltitude, p]

-- Exact entry and exit, including aircraft exchange symmetry.
example : coaltEntryExit p 100 (-10) = (5, 11) := by
  norm_num [coaltEntryExit, thetaH, p]

example : coaltEntryExit p (-100) 10 = (5, 11) := by
  norm_num [coaltEntryExit, thetaH, p]

example : (verticalInterval p w 100 (-10)).entry = 5 ∧
    (verticalInterval p w 100 (-10)).exit = 11 := by
  norm_num [verticalInterval, coaltEntryExit, thetaH, p, w]

-- Test both sides of the exact warning endpoints against the original predicate.
example : ¬ verticalWCVAt p 100 (-10) (49 / 10) := by
  norm_num [verticalWCVAt, verticalWCV, timeToCoaltitude, p]

example : verticalWCVAt p 100 (-10) 5 := by
  norm_num [verticalWCVAt, verticalWCV, timeToCoaltitude, p]

example : verticalWCVAt p 100 (-10) 11 := by
  norm_num [verticalWCVAt, verticalWCV, timeToCoaltitude, p]

example : ¬ verticalWCVAt p 100 (-10) (111 / 10) := by
  norm_num [verticalWCVAt, verticalWCV, timeToCoaltitude, p]

-- A lookahead ending exactly at entry must return a singleton, not an empty interval.
example : (verticalInterval p untilEntry 100 (-10)).entry = 5 ∧
    (verticalInterval p untilEntry 100 (-10)).exit = 5 := by
  norm_num [verticalInterval, coaltEntryExit, thetaH, p, untilEntry]

example : (verticalInterval p fromExit 100 (-10)).entry = 11 ∧
    (verticalInterval p fromExit 100 (-10)).exit = 11 := by
  norm_num [verticalInterval, coaltEntryExit, thetaH, p, fromExit]

-- Windows wholly before and after the warning have reversed (empty) endpoints.
example : ¬ (verticalInterval p beforeEntry 100 (-10)).Nonempty := by
  norm_num [EntryExit.Nonempty, verticalInterval, coaltEntryExit, thetaH,
    EntryExit.empty, p, beforeEntry]

example : ¬ (verticalInterval p afterExit 100 (-10)).Nonempty := by
  norm_num [EntryExit.Nonempty, verticalInterval, coaltEntryExit, thetaH,
    EntryExit.empty, p, afterExit]

-- A window wholly inside the warning must retain both window boundaries.
example : (verticalInterval p insideWarning 100 (-10)).entry = 6 ∧
    (verticalInterval p insideWarning 100 (-10)).exit = 9 := by
  norm_num [verticalInterval, coaltEntryExit, thetaH, p, insideWarning]

-- Zero vertical speed follows both branches of the interval algorithm.
example : (verticalInterval p w 10 0).entry = 0 ∧
    (verticalInterval p w 10 0).exit = 20 := by
  norm_num [verticalInterval, EntryExit.whole, p, w]

example : ¬ (verticalInterval p w 11 0).Nonempty := by
  norm_num [EntryExit.Nonempty, verticalInterval, EntryExit.empty, p, w]

-- TCOA=0 is permitted in PVS and reduces this case to the altitude threshold.
example : coaltEntryExit zeroTime 100 (-10) = (9, 11) := by
  norm_num [coaltEntryExit, thetaH, zeroTime]

example : ¬ verticalWCV zeroTime 11 (-10) := by
  norm_num [verticalWCV, timeToCoaltitude, zeroTime]

-- The unbounded entry/exit theorem also quantifies over negative observation times.
example : coaltEntryExit p 100 10 = (-15, -9) := by
  norm_num [coaltEntryExit, thetaH, p]

example : verticalWCVAt p 100 10 (-15) := by
  norm_num [verticalWCVAt, verticalWCV, timeToCoaltitude, p]

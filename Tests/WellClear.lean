module

import Daidalus
import Mathlib.Tactic.NormNum.RealSqrt

/-!
Independent three-dimensional expectations with artificial thresholds: horizontal
TCPA=5 and DTHR=10; vertical TCOA=5 and ZTHR=10. In the reference encounter,
horizontal and vertical warning intervals are both [5,11].
-/

open Daidalus

private noncomputable def p : WellClearThresholds :=
  ⟨⟨5, 10, by norm_num, by norm_num⟩, ⟨5, 10, by norm_num, by norm_num⟩⟩
private noncomputable def zeroHorizontalTime : WellClearThresholds :=
  ⟨⟨0, 10, by norm_num, by norm_num⟩, p.vertical⟩
private noncomputable def w : Lookahead := ⟨0, 20, by norm_num, by norm_num⟩
private noncomputable def untilEntry : Lookahead := ⟨0, 5, by norm_num, by norm_num⟩
private noncomputable def beforeEntry : Lookahead := ⟨0, 4, by norm_num, by norm_num⟩
private noncomputable def middle : Lookahead := ⟨6, 9, by norm_num, by norm_num⟩
private noncomputable def fromTen : Lookahead := ⟨10, 20, by norm_num, by norm_num⟩
private noncomputable def afterExit : Lookahead := ⟨12, 20, by norm_num, by norm_num⟩
private noncomputable def horizon : PositiveHorizon := ⟨20, by norm_num⟩
private noncomputable def five : PositiveHorizon := ⟨5, by norm_num⟩
private noncomputable def four : PositiveHorizon := ⟨4, by norm_num⟩
private noncomputable def nine : PositiveHorizon := ⟨9, by norm_num⟩

-- This tactic only unfolds the verified definitions and proves exact numerical
-- arithmetic. Expected answers below are specified independently of the algorithm.
macro "wcv_numbers" : tactic => `(tactic|
  norm_num [WCVTCPAInterval, WCVInterval, assembleWCVInterval,
    EntryExit.shiftInside, EntryExit.singleton, EntryExit.positiveDuration,
    EntryExit.empty, EntryExit.whole, EntryExit.Nonempty, EntryExit.Mem,
    WCVTCPADetection, WCVDetection, WCVTCPA, WCV, horizontalWCV,
    tcpaTimeVariable, tcpa_eq_horizontalTCA, horizontalTCA,
    horizontalTCPAInterval, horizontalTCPARawInterval, tcpALower, thetaD,
    horizontalDelta, det, sqNorm, dot, verticalInterval, coaltEntryExit,
    thetaH, verticalWCV, verticalWCVAt, timeToCoaltitude, Lookahead.horizon,
    Lookahead.fromZero, p, zeroHorizontalTime, w, untilEntry, beforeEntry,
    middle, fromTen, afterExit, horizon, five, four, nine, smul_eq_mul])

-- Both warnings overlap on [5,11].
example : (WCVTCPAInterval p w ((100, 0), 100) ((-10, 0), -10)).entry = 5 ∧
    (WCVTCPAInterval p w ((100, 0), 100) ((-10, 0), -10)).exit = 11 := by wcv_numbers

-- Vertical warning begins later, or ends earlier, than the horizontal warning.
example : (WCVTCPAInterval p w ((100, 0), 140) ((-10, 0), -10)).entry = 9 ∧
    (WCVTCPAInterval p w ((100, 0), 140) ((-10, 0), -10)).exit = 11 := by wcv_numbers

example : (WCVTCPAInterval p w ((100, 0), 60) ((-10, 0), -10)).entry = 5 ∧
    (WCVTCPAInterval p w ((100, 0), 60) ((-10, 0), -10)).exit = 7 := by wcv_numbers

-- Disjoint warnings retain NASA's shifted reversed-endpoint empty encoding.
example : (WCVTCPAInterval p w ((100, 0), 200) ((-10, 0), -10)).entry = 20 ∧
    (WCVTCPAInterval p w ((100, 0), 200) ((-10, 0), -10)).exit = 15 := by wcv_numbers

example : (WCVTCPAInterval p w ((100, 0), 0) ((-10, 0), 10)).entry = 1 ∧
    (WCVTCPAInterval p w ((100, 0), 0) ((-10, 0), 10)).exit = 0 := by wcv_numbers

-- An empty vertical interval returns the original window's empty encoding.
example : (WCVTCPAInterval p w ((100, 0), 11) ((-10, 0), 0)).entry = 20 ∧
    (WCVTCPAInterval p w ((100, 0), 11) ((-10, 0), 0)).exit = 0 := by wcv_numbers

-- Vertical singleton: test horizontal membership at that exact absolute time.
example : (WCVTCPAInterval p untilEntry ((100, 0), 100) ((-10, 0), -10)).entry = 5 ∧
    (WCVTCPAInterval p untilEntry ((100, 0), 100) ((-10, 0), -10)).exit = 5 := by wcv_numbers

example : ¬ (WCVTCPAInterval p untilEntry ((200, 0), 100) ((-10, 0), -10)).Nonempty := by
  wcv_numbers

-- A horizontal grazing singleton survives inside a longer vertical interval.
example : (WCVTCPAInterval zeroHorizontalTime w ((100, 10), 100) ((-10, 0), -10)).entry = 10 ∧
    (WCVTCPAInterval zeroHorizontalTime w ((100, 10), 100) ((-10, 0), -10)).exit = 10 := by
  wcv_numbers

-- Two nontrivial intervals touching at one endpoint yield a singleton, not emptiness.
example : (WCVTCPAInterval p w ((100, 0), 160) ((-10, 0), -10)).entry = 11 ∧
    (WCVTCPAInterval p w ((100, 0), 160) ((-10, 0), -10)).exit = 11 := by wcv_numbers

-- Nonzero lookahead start and independent clipping of both endpoints.
example : (WCVTCPAInterval p middle ((100, 0), 100) ((-10, 0), -10)).entry = 6 ∧
    (WCVTCPAInterval p middle ((100, 0), 100) ((-10, 0), -10)).exit = 9 := by wcv_numbers

example : (WCVTCPAInterval p fromTen ((100, 0), 100) ((-10, 0), -10)).entry = 10 ∧
    (WCVTCPAInterval p fromTen ((100, 0), 100) ((-10, 0), -10)).exit = 11 := by wcv_numbers

example : ¬ (WCVTCPAInterval p afterExit ((100, 0), 100) ((-10, 0), -10)).Nonempty := by
  wcv_numbers

example : ¬ (WCVTCPAInterval p beforeEntry ((100, 0), 100) ((-10, 0), -10)).Nonempty := by
  wcv_numbers

-- Constant violations, one stationary channel, and aircraft exchange.
example : (WCVTCPAInterval p w ((0, 0), 0) ((0, 0), 0)).entry = 0 ∧
    (WCVTCPAInterval p w ((0, 0), 0) ((0, 0), 0)).exit = 20 := by wcv_numbers

example : (WCVTCPAInterval p w ((6, 8), 100) ((0, 0), -10)).entry = 5 ∧
    (WCVTCPAInterval p w ((6, 8), 100) ((0, 0), -10)).exit = 11 := by wcv_numbers

example : (WCVTCPAInterval p w ((100, 0), 10) ((-10, 0), 0)).entry = 5 ∧
    (WCVTCPAInterval p w ((100, 0), 10) ((-10, 0), 0)).exit = 11 := by wcv_numbers

example : (WCVTCPAInterval p w ((-100, 0), -100) ((10, 0), 10)).entry = 5 ∧
    (WCVTCPAInterval p w ((-100, 0), -100) ((10, 0), 10)).exit = 11 := by wcv_numbers

example : (WCVTCPAInterval p w ((30, 40), 100) ((-3, -4), -10)).entry = 5 ∧
    (WCVTCPAInterval p w ((30, 40), 100) ((-3, -4), -10)).exit = 11 := by wcv_numbers

-- A positive result means a simultaneous 3D warning occurs at some lookahead time.
example : WCVTCPADetection p 0 (by norm_num) horizon ((100, 0), 100) ((-10, 0), -10) := by
  wcv_numbers

example : ¬ WCVTCPADetection p 0 (by norm_num) horizon ((100, 0), 11) ((-10, 0), 0) := by
  wcv_numbers

example : ¬ WCVTCPADetection p 0 (by norm_num) four ((100, 0), 100) ((-10, 0), -10) := by
  wcv_numbers

example : WCVTCPADetection p 0 (by norm_num) five ((100, 0), 100) ((-10, 0), -10) := by
  wcv_numbers

example : WCVTCPADetection p 6 (by norm_num) nine ((100, 0), 100) ((-10, 0), -10) := by
  wcv_numbers

example : ¬ WCVTCPADetection p 12 (by norm_num) horizon ((100, 0), 100) ((-10, 0), -10) := by
  wcv_numbers

-- The original detector's equal and reversed endpoint branches are preserved.
example : WCVTCPADetection p 5 (by norm_num) five ((100, 0), 100) ((-10, 0), -10) := by
  wcv_numbers

example : ¬ WCVTCPADetection p 4 (by norm_num) four ((100, 0), 100) ((-10, 0), -10) := by
  wcv_numbers

example : ¬ WCVTCPADetection p 21 (by norm_num) horizon ((100, 0), 100) ((-10, 0), -10) := by
  wcv_numbers

-- Separate future warnings are insufficient when their time intervals do not overlap.
example : (horizontalTCPAInterval p.horizontal horizon (100, 0) (-10, 0)).Nonempty ∧
    (verticalInterval p.vertical w 200 (-10)).Nonempty ∧
    ¬ WCVTCPADetection p 0 (by norm_num) horizon ((100, 0), 200) ((-10, 0), -10) := by
  wcv_numbers

-- Evaluate the original 3D predicate at and immediately outside the interval boundaries.
example : ¬ WCVTCPA p (((100, 0), 100) + (49 / 10 : ℝ) • ((-10, 0), -10)) ((-10, 0), -10) := by
  wcv_numbers

example : WCVTCPA p (((100, 0), 100) + (5 : ℝ) • ((-10, 0), -10)) ((-10, 0), -10) := by
  wcv_numbers

example : WCVTCPA p (((100, 0), 100) + (11 : ℝ) • ((-10, 0), -10)) ((-10, 0), -10) := by
  wcv_numbers

example : ¬ WCVTCPA p (((100, 0), 100) + (111 / 10 : ℝ) • ((-10, 0), -10)) ((-10, 0), -10) := by
  wcv_numbers

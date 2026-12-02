module

import Daidalus
import Mathlib.Tactic.NormNum.RealSqrt

/-!
Regression tests for `tep`, `safe_tau` (including a rational non-convexity /
soundness-only witness), and the complete four-detector WellClear inclusion lattice
`WCV_tau ⊂ WCV_tcpa ⊂ WCV_taumod ⊂ WCV_tep` exhibited along a single encounter.
-/

open Daidalus

private noncomputable def p : HorizontalThresholds := ⟨5, 10, by norm_num, by norm_num⟩
private noncomputable def zeroTime : HorizontalThresholds := ⟨0, 10, by norm_num, by norm_num⟩
private noncomputable def pNonConvex : HorizontalThresholds :=
  ⟨5 / 2, 25, by norm_num, by norm_num⟩
private noncomputable def w3 : Lookahead := ⟨0, 3, by norm_num, by norm_num⟩
private noncomputable def w20 : Lookahead := ⟨0, 20, by norm_num, by norm_num⟩
private noncomputable def wGap : Lookahead := ⟨19 / 12, 5 / 3, by norm_num, by norm_num⟩
private noncomputable def w3d : WellClearThresholds :=
  ⟨p, ⟨5, 10, by norm_num, by norm_num⟩⟩
private noncomputable def w3dNonConvex : WellClearThresholds :=
  ⟨pNonConvex, ⟨5, 10, by norm_num, by norm_num⟩⟩
private noncomputable def h3 : PositiveHorizon := ⟨3, by norm_num⟩
private noncomputable def h20 : PositiveHorizon := ⟨20, by norm_num⟩

macro "lattice_numbers" : tactic => `(tactic|
  norm_num [WCVTepInterval, WCVTepDetection, WCVTep,
    WCVTauInterval, WCVTauDetection, WCVTau,
    WCVTaumodInterval, WCVTaumodDetection, WCVTaumod,
    WCVTCPAInterval, WCVTCPADetection, WCVTCPA,
    WCVInterval, assembleWCVInterval, WCVDetection, WCV,
    EntryExit.shiftInside, EntryExit.singleton, EntryExit.positiveDuration,
    EntryExit.empty, EntryExit.whole, EntryExit.Nonempty, EntryExit.Mem,
    horizontalWCVTep, horizontalWCVTepDef, horizontalTepInterval, horizontalTepRawInterval,
    horizontalWCVTau, horizontalTauInterval, horizontalTauRawInterval,
    horizontalWCVTaumod, horizontalWCVTCPA, horizontalWCV,
    tepTimeVariable, tep, safeTauTimeVariable, safeTau, tau,
    taumodTimeVariable, taumod, tauModDef, tcpaTimeVariable, tcpa_eq_horizontalTCA,
    horizontalTCA, tauA, tauB, tauC, taumodA, taumodB, taumodC,
    discr, quadRoot, thetaD, horizontalDelta, det, sqNorm, dot,
    verticalInterval, coaltEntryExit, thetaH, verticalWCV, verticalWCVAt,
    timeToCoaltitude, Lookahead.horizon, Lookahead.fromZero,
    p, zeroTime, pNonConvex, w3, w20, wGap, w3d, w3dNonConvex, h3, h20, smul_eq_mul])

-- =========================================================================
-- 1. Horizontal and 3D `tep` detector tests
-- =========================================================================

-- Head-on: Theta_D(-1) = 9, Theta_D(1) = 11, TEP = 5 -> [4, 11] (1s earlier than TCPA [5, 11]).
example : horizontalTepRawInterval p 20 (100, 0) (-10, 0) = (4, 11) := by
  lattice_numbers

example : (horizontalTepInterval p h20 (100, 0) (-10, 0)).entry = 4 ∧
    (horizontalTepInterval p h20 (100, 0) (-10, 0)).exit = 11 := by
  lattice_numbers

-- Exact boundary membership for `tep`.
example : ¬ (horizontalTepInterval p h20 (100, 0) (-10, 0)).Mem (39 / 10) := by
  lattice_numbers

example : (horizontalTepInterval p h20 (100, 0) (-10, 0)).Mem 4 := by
  lattice_numbers

example : (horizontalTepInterval p h20 (100, 0) (-10, 0)).Mem 11 := by
  lattice_numbers

-- Clipping at entry (singleton), before entry (empty), stationary, diverging, miss, grazing.
example : horizontalTepRawInterval p 4 (100, 0) (-10, 0) = (4, 4) := by
  lattice_numbers

example : horizontalTepRawInterval p 3 (100, 0) (-10, 0) = (3, 0) := by
  lattice_numbers

example : horizontalTepRawInterval p 20 (10, 0) 0 = (0, 20) := by
  lattice_numbers

example : horizontalTepRawInterval p 20 (11, 0) 0 = (20, 0) := by
  lattice_numbers

example : horizontalTepRawInterval p 20 (50, 0) (10, 0) = (20, 0) := by
  lattice_numbers

example : horizontalTepRawInterval p 20 (50, 11) (-10, 0) = (20, 0) := by
  lattice_numbers

example : horizontalTepRawInterval p 20 (100, 10) (-10, 0) = (5, 10) := by
  lattice_numbers

example : horizontalTepRawInterval zeroTime 20 (100, 0) (-10, 0) = (9, 11) := by
  lattice_numbers

-- Aircraft exchange symmetry and 3D `WCVTep` intersection ([4, 11] ∩ [5, 11] = [5, 11]).
example : horizontalTepRawInterval p 20 (-100, 0) (10, 0) = (4, 11) := by
  lattice_numbers

example : (WCVTepInterval w3d w20 ((100, 0), 100) ((-10, 0), -10)).entry = 5 ∧
    (WCVTepInterval w3d w20 ((100, 0), 100) ((-10, 0), -10)).exit = 11 := by
  lattice_numbers

example : (WCVTepInterval w3d w20 ((100, 0), 90) ((-10, 0), -10)).entry = 4 ∧
    (WCVTepInterval w3d w20 ((100, 0), 90) ((-10, 0), -10)).exit = 10 := by
  lattice_numbers

-- =========================================================================
-- 2. Horizontal and 3D `safe_tau`: soundness-only & explicit non-convexity
-- =========================================================================

-- Rational non-convexity witness: DTHR = 25, TAU = 5/2, s = (48, 24), v = (-24, 0).
-- Warning set in [0, 3] is the DISJOINT union [0, 3/2] ∪ [41/24, 55/24]!
-- The sound interval algorithm returns its convex hull [0, 55/24].
example : horizontalTauRawInterval pNonConvex 3 (48, 24) (-24, 0) = (0, 55 / 24) := by
  lattice_numbers

-- Soundness holds at both endpoints (0 and 55/24) and outside (7/3),
-- yet the interior point t = 19/12 ∈ (0, 55/24) is NOT a warning!
example : horizontalWCVTau pNonConvex ((48, 24) + (0 : ℝ) • (-24, 0)) (-24, 0) ∧
    ¬ horizontalWCVTau pNonConvex ((48, 24) + (19 / 12 : ℝ) • (-24, 0)) (-24, 0) ∧
    horizontalWCVTau pNonConvex ((48, 24) + (55 / 24 : ℝ) • (-24, 0)) (-24, 0) ∧
    ¬ horizontalWCVTau pNonConvex ((48, 24) + (7 / 3 : ℝ) • (-24, 0)) (-24, 0) := by
  lattice_numbers

-- 3D `WCVTauInterval` returns [0, 55/24] on [0, 3], yet 3D detection over the interior
-- gap window [19/12, 5/3] accurately returns False!
example : (WCVTauInterval w3dNonConvex w3 ((48, 24), 0) ((-24, 0), 0)).entry = 0 ∧
    (WCVTauInterval w3dNonConvex w3 ((48, 24), 0) ((-24, 0), 0)).exit = 55 / 24 := by
  lattice_numbers

example : ¬ WCVTauDetection w3dNonConvex (19 / 12) (by norm_num) ⟨5 / 3, by norm_num⟩
    ((48, 24), 0) ((-24, 0), 0) := by
  lattice_numbers

-- Stopping lookahead at T = 3/2 exercises the `Dout < Din` branch (only tau-interval active).
example : horizontalTauRawInterval pNonConvex (3 / 2) (48, 24) (-24, 0) = (0, 3 / 2) := by
  lattice_numbers

-- When `discr < 0` (e.g. grazing at y = 10 with TAU = 1, V = 10: discr = 10000 - 40000 < 0),
-- `tauin > tauout` drops the tau branch and returns only the proximity interval [10, 10].
example : horizontalTauRawInterval ⟨1, 10, by norm_num, by norm_num⟩ 20 (100, 10) (-10, 0) =
    (10, 10) := by
  lattice_numbers

-- Both sub-intervals empty in [0, 4] returns (4, 0).
example : horizontalTauRawInterval p 4 (100, 0) (-10, 0) = (4, 0) := by
  lattice_numbers

-- Stationary inside, stationary outside, moving inside, diverging, and miss for `safe_tau`.
example : horizontalTauRawInterval p 20 (10, 0) 0 = (0, 20) := by
  lattice_numbers

example : horizontalTauRawInterval p 20 (11, 0) 0 = (20, 0) := by
  lattice_numbers

example : horizontalTauRawInterval p 20 (0, 0) (10, 0) = (0, 1) := by
  lattice_numbers

example : horizontalTauRawInterval p 20 (50, 0) (10, 0) = (20, 0) := by
  lattice_numbers

example : horizontalTauRawInterval p 20 (50, 11) (-10, 0) = (20, 0) := by
  lattice_numbers

-- 3D `WCVTauDetection` handles positive, negative, singleton, and reversed windows.
example : WCVTauDetection w3d 0 (by norm_num) h20 ((100, 0), 100) ((-10, 0), -10) := by
  lattice_numbers

example : WCVTauDetection w3d 6 (by norm_num) ⟨6, by norm_num⟩ ((100, 0), 100) ((-10, 0), -10) := by
  lattice_numbers

example : ¬ WCVTauDetection w3d 21 (by norm_num) h20 ((100, 0), 100) ((-10, 0), -10) := by
  lattice_numbers

-- =========================================================================
-- 3. Strict four-detector inclusion chain along one single encounter:
--    WCV_tau ⊂neq WCV_tcpa ⊂neq WCV_taumod ⊂neq WCV_tep
--    Thresholds: TTHR = 5, DTHR = 10, TCOA = 5, ZTHR = 10.
--    Encounter: s = ((100, 6), 0), v = ((-10, 0), 0).
-- =========================================================================

-- At t = 4.5: ONLY WCVTep warns (strict separation WCV_taumod ⊂neq WCV_tep).
example : WCVTep w3d (((100, 6), 0) + (9 / 2 : ℝ) • ((-10, 0), 0)) ((-10, 0), 0) ∧
    ¬ WCVTaumod w3d (((100, 6), 0) + (9 / 2 : ℝ) • ((-10, 0), 0)) ((-10, 0), 0) ∧
    ¬ WCVTCPA w3d (((100, 6), 0) + (9 / 2 : ℝ) • ((-10, 0), 0)) ((-10, 0), 0) ∧
    ¬ WCVTau w3d (((100, 6), 0) + (9 / 2 : ℝ) • ((-10, 0), 0)) ((-10, 0), 0) := by
  lattice_numbers

-- At t = 4.9: WCVTep and WCVTaumod warn, TCPA and Tau do not (WCV_tcpa ⊂neq WCV_taumod).
example : WCVTep w3d (((100, 6), 0) + (49 / 10 : ℝ) • ((-10, 0), 0)) ((-10, 0), 0) ∧
    WCVTaumod w3d (((100, 6), 0) + (49 / 10 : ℝ) • ((-10, 0), 0)) ((-10, 0), 0) ∧
    ¬ WCVTCPA w3d (((100, 6), 0) + (49 / 10 : ℝ) • ((-10, 0), 0)) ((-10, 0), 0) ∧
    ¬ WCVTau w3d (((100, 6), 0) + (49 / 10 : ℝ) • ((-10, 0), 0)) ((-10, 0), 0) := by
  lattice_numbers

-- At t = 5.0: WCVTep, WCVTaumod, and WCVTCPA warn, Tau does not (WCV_tau ⊂neq WCV_tcpa).
example : WCVTep w3d (((100, 6), 0) + (5 : ℝ) • ((-10, 0), 0)) ((-10, 0), 0) ∧
    WCVTaumod w3d (((100, 6), 0) + (5 : ℝ) • ((-10, 0), 0)) ((-10, 0), 0) ∧
    WCVTCPA w3d (((100, 6), 0) + (5 : ℝ) • ((-10, 0), 0)) ((-10, 0), 0) ∧
    ¬ WCVTau w3d (((100, 6), 0) + (5 : ℝ) • ((-10, 0), 0)) ((-10, 0), 0) := by
  lattice_numbers

-- At t = 6.0: ALL FOUR detectors warn.
example : WCVTep w3d (((100, 6), 0) + (6 : ℝ) • ((-10, 0), 0)) ((-10, 0), 0) ∧
    WCVTaumod w3d (((100, 6), 0) + (6 : ℝ) • ((-10, 0), 0)) ((-10, 0), 0) ∧
    WCVTCPA w3d (((100, 6), 0) + (6 : ℝ) • ((-10, 0), 0)) ((-10, 0), 0) ∧
    WCVTau w3d (((100, 6), 0) + (6 : ℝ) • ((-10, 0), 0)) ((-10, 0), 0) := by
  lattice_numbers

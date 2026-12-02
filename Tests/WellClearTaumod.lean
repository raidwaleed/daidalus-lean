module

import Daidalus
import Mathlib.Tactic.NormNum.RealSqrt

/-!
Three-dimensional `WCVTaumod` regression tests, covering overlap, disjointness,
vertical singletons, aircraft exchange symmetry, equal/reversed windows, strict
inclusion over `WCVTCPA`, and real RTCA DO-365 / FAA DAA parameters
(`TAUMOD = 35 s`, `DTHR = 4000 ft`, `TCOA = 0 s`, `ZTHR = 450 ft`).
-/

open Daidalus

private noncomputable def p : WellClearThresholds :=
  ⟨⟨3, 20, by norm_num, by norm_num⟩, ⟨5, 10, by norm_num, by norm_num⟩⟩
private noncomputable def do365 : WellClearThresholds :=
  ⟨⟨35, 4000, by norm_num, by norm_num⟩, ⟨0, 450, by norm_num, by norm_num⟩⟩
private noncomputable def w : Lookahead := ⟨0, 20, by norm_num, by norm_num⟩
private noncomputable def w300 : Lookahead := ⟨0, 300, by norm_num, by norm_num⟩
private noncomputable def untilSix : Lookahead := ⟨0, 6, by norm_num, by norm_num⟩
private noncomputable def beforeSix : Lookahead := ⟨0, 5, by norm_num, by norm_num⟩
private noncomputable def middle : Lookahead := ⟨7, 10, by norm_num, by norm_num⟩
private noncomputable def horizon : PositiveHorizon := ⟨20, by norm_num⟩
private noncomputable def horizon300 : PositiveHorizon := ⟨300, by norm_num⟩
private noncomputable def six : PositiveHorizon := ⟨6, by norm_num⟩
private noncomputable def five : PositiveHorizon := ⟨5, by norm_num⟩

macro "wcv_taumod_numbers" : tactic => `(tactic|
  norm_num [WCVTaumodInterval, WCVTaumodDetection, WCVTaumod,
    WCVTCPAInterval, WCVTCPADetection, WCVTCPA,
    WCVInterval, assembleWCVInterval, WCVDetection, WCV,
    EntryExit.shiftInside, EntryExit.singleton, EntryExit.positiveDuration,
    EntryExit.empty, EntryExit.whole, EntryExit.Nonempty, EntryExit.Mem,
    horizontalWCV, taumodTimeVariable, taumod, tauModDef,
    tcpaTimeVariable, tcpa_eq_horizontalTCA, horizontalTCA,
    horizontalTaumodInterval, horizontalTaumodRawInterval,
    horizontalTCPAInterval, horizontalTCPARawInterval, tcpALower,
    taumodA, taumodB, taumodC, discr, quadRoot, thetaD, horizontalDelta, det,
    sqNorm, dot, verticalInterval, coaltEntryExit, thetaH, verticalWCV,
    verticalWCVAt, timeToCoaltitude, Lookahead.horizon, Lookahead.fromZero,
    p, do365, w, w300, untilSix, beforeSix, middle, horizon, horizon300, six, five,
    smul_eq_mul])

-- Horizontal [6, 12] intersected with vertical [5, 11] yields [6, 11].
example : (WCVTaumodInterval p w ((100, 0), 100) ((-10, 0), -10)).entry = 6 ∧
    (WCVTaumodInterval p w ((100, 0), 100) ((-10, 0), -10)).exit = 11 := by
  wcv_taumod_numbers

-- Strict 3D inclusion over TCPA: TCPA interval is [7, 11], while taumod detects at t = 6.
example : WCVTaumod p (((100, 0), 100) + (6 : ℝ) • ((-10, 0), -10)) ((-10, 0), -10) ∧
    ¬ WCVTCPA p (((100, 0), 100) + (6 : ℝ) • ((-10, 0), -10)) ((-10, 0), -10) := by
  wcv_taumod_numbers

-- Aircraft exchange symmetry in 3D.
example : (WCVTaumodInterval p w ((-100, 0), -100) ((10, 0), 10)).entry = 6 ∧
    (WCVTaumodInterval p w ((-100, 0), -100) ((10, 0), 10)).exit = 11 := by
  wcv_taumod_numbers

-- Vertical interval starts later than horizontal entry (vertical [9, 15] ∩ horizontal [6, 12] = [9, 12]).
example : (WCVTaumodInterval p w ((100, 0), 140) ((-10, 0), -10)).entry = 9 ∧
    (WCVTaumodInterval p w ((100, 0), 140) ((-10, 0), -10)).exit = 12 := by
  wcv_taumod_numbers

-- Disjoint 3D intervals: horizontal [6, 12] vs vertical [15, 20].
example : ¬ (WCVTaumodInterval p w ((100, 0), 200) ((-10, 0), -10)).Nonempty := by
  wcv_taumod_numbers

-- Touching singleton at t = 6 (window [0, 6] touches horizontal entry 6 inside vertical [5, 6]).
example : (WCVTaumodInterval p untilSix ((100, 0), 100) ((-10, 0), -10)).entry = 6 ∧
    (WCVTaumodInterval p untilSix ((100, 0), 100) ((-10, 0), -10)).exit = 6 := by
  wcv_taumod_numbers

-- Window [0, 5] stops before horizontal entry 6.
example : ¬ (WCVTaumodInterval p beforeSix ((100, 0), 100) ((-10, 0), -10)).Nonempty := by
  wcv_taumod_numbers

-- Interior lookahead clipping [7, 10].
example : (WCVTaumodInterval p middle ((100, 0), 100) ((-10, 0), -10)).entry = 7 ∧
    (WCVTaumodInterval p middle ((100, 0), 100) ((-10, 0), -10)).exit = 10 := by
  wcv_taumod_numbers

-- Detection including equal (B = T) and reversed (B > T) endpoint branches.
example : WCVTaumodDetection p 0 (by norm_num) horizon ((100, 0), 100) ((-10, 0), -10) := by
  wcv_taumod_numbers

example : WCVTaumodDetection p 0 (by norm_num) six ((100, 0), 100) ((-10, 0), -10) := by
  wcv_taumod_numbers

example : ¬ WCVTaumodDetection p 0 (by norm_num) five ((100, 0), 100) ((-10, 0), -10) := by
  wcv_taumod_numbers

example : WCVTaumodDetection p 6 (by norm_num) six ((100, 0), 100) ((-10, 0), -10) := by
  wcv_taumod_numbers

example : ¬ WCVTaumodDetection p 5 (by norm_num) five ((100, 0), 100) ((-10, 0), -10) := by
  wcv_taumod_numbers

example : ¬ WCVTaumodDetection p 21 (by norm_num) horizon ((100, 0), 100) ((-10, 0), -10) := by
  wcv_taumod_numbers

-- Real RTCA DO-365 / FAA DAA 3D encounter:
-- Horizontal [70, 210] s intersected with vertical co-altitude band:
-- sz = 1500 ft, vz = -10 ft/s, ZTHR = 450 ft, TCOA = 0 s -> vertical [105, 195] s!
example : (WCVTaumodInterval do365 w300 ((10000, 0), 1500) ((-200 / 3, 0), -10)).entry = 105 ∧
    (WCVTaumodInterval do365 w300 ((10000, 0), 1500) ((-200 / 3, 0), -10)).exit = 195 := by
  wcv_taumod_numbers

-- Co-altitude level encounter (sz = 0, vz = 0) with RTCA DO-365 thresholds:
-- 3D interval equals horizontal [70, 210] s!
example : (WCVTaumodInterval do365 w300 ((10000, 0), 0) ((-200 / 3, 0), 0)).entry = 70 ∧
    (WCVTaumodInterval do365 w300 ((10000, 0), 0) ((-200 / 3, 0), 0)).exit = 210 := by
  wcv_taumod_numbers

-- RTCA DO-365 encounter vertically separated above ZTHR = 450 ft (sz = 500, vz = 0): no alert.
example : ¬ WCVTaumodDetection do365 0 (by norm_num) horizon300 ((10000, 0), 500)
    ((-200 / 3, 0), 0) := by
  wcv_taumod_numbers

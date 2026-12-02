module

public import Daidalus.WellClear
public import Daidalus.HorizontalTaumod

@[expose] public section

/-!
# Three-dimensional `taumod` well-clear instantiation

Independent translation of NASA DAIDALUS `PVS/WellClear/WCV_taumod.pvs`,
instantiating the generic three-dimensional theorems in `Daidalus.WellClear`
with the verified horizontal modified-tau (`taumod`) detector (RTCA DO-365 / FAA DAA).
Also includes the `WCV_tcpa` → `WCV_taumod` inclusion corollary from `WCV_inclusion.pvs`.
See `SOURCE_MAP.md` and `NOTICE.md`.
-/

namespace Daidalus

/-- Port of PVS `WCV_taumod`: three-dimensional modified-tau well-clear violation. -/
def WCVTaumod (p : WellClearThresholds) (s v : Vec3) : Prop :=
  WCV p (taumodTimeVariable p.horizontal) s v

/-- Port of PVS `WCV_taumod_symmetric`. -/
theorem WCV_taumod_symmetric (p : WellClearThresholds) :
    WCVSymmetric p (taumodTimeVariable p.horizontal) :=
  WCV_symmetric p (taumodTimeVariable p.horizontal) (taumod_symm p.horizontal)

/-- Port of PVS `WCV_taumod_local_convexity`. -/
theorem WCV_taumod_local_convexity (p : WellClearThresholds) :
    WCVLocallyConvex p (taumodTimeVariable p.horizontal) :=
  WCV_locally_convex p (taumodTimeVariable p.horizontal)
    ⟨horizontalTaumodInterval p.horizontal, horizontal_WCV_taumod_interval_correct p.horizontal⟩

/-- Port of PVS `WCV_taumod_interval`. -/
noncomputable def WCVTaumodInterval (p : WellClearThresholds) (w : Lookahead)
    (s v : Vec3) : EntryExit w :=
  WCVInterval p (taumodTimeVariable p.horizontal) (horizontalTaumodInterval p.horizontal) w s v

/-- Port of PVS `WCV_taumod_interval_correct`. -/
theorem WCV_taumod_interval_correct (p : WellClearThresholds) (w : Lookahead)
    (s v : Vec3) (t : ℝ) (ht : w.start ≤ t ∧ t ≤ w.finish) :
    WCVTaumod p (s + t • v) v ↔ (WCVTaumodInterval p w s v).Mem t :=
  WCV_interval_correct p (taumodTimeVariable p.horizontal)
    (horizontalTaumodInterval p.horizontal)
    (horizontal_WCV_taumod_interval_correct p.horizontal) w s v t ht

/-- Concrete `taumod` instantiation of `WCV_interval_sound`. -/
theorem WCV_taumod_interval_sound (p : WellClearThresholds) (w : Lookahead) (s v : Vec3) :
    IntervalSoundFor (fun t => WCVTaumod p (s + t • v) v) (WCVTaumodInterval p w s v) :=
  WCV_interval_sound p (taumodTimeVariable p.horizontal)
    (horizontalTaumodInterval p.horizontal)
    (horizontal_WCV_taumod_interval_sound p.horizontal) w s v

/-- Port of PVS `WCV_taumod_detection`. -/
noncomputable def WCVTaumodDetection (p : WellClearThresholds) (B : ℝ) (hB : 0 ≤ B)
    (T : PositiveHorizon) (s v : Vec3) : Prop :=
  WCVDetection p (taumodTimeVariable p.horizontal)
    (horizontalTaumodInterval p.horizontal) B hB T s v

/-- Port of PVS `WCV_taumod_detection_correct` on the source domain `0 ≤ B < T`. -/
theorem WCV_taumod_detection_correct (p : WellClearThresholds) (w : Lookahead)
    (s v : Vec3) :
    WCVTaumodDetection p w.start w.start_nonneg w.horizon s v ↔
      ∃ t : ℝ, (w.start ≤ t ∧ t ≤ w.finish) ∧ WCVTaumod p (s + t • v) v :=
  WCV_detection_correct p (taumodTimeVariable p.horizontal)
    (horizontalTaumodInterval p.horizontal)
    (horizontal_WCV_taumod_interval_correct p.horizontal) w s v

/-- All-window extension of `WCV_taumod_detection_correct` (including `B = T` and `T < B`). -/
theorem WCV_taumod_detection_all_windows_correct (p : WellClearThresholds) (B : ℝ) (hB : 0 ≤ B)
    (T : PositiveHorizon) (s v : Vec3) :
    WCVTaumodDetection p B hB T s v ↔
      ∃ t : ℝ, (B ≤ t ∧ t ≤ T.val) ∧ WCVTaumod p (s + t • v) v :=
  WCV_detection_all_windows_correct p (taumodTimeVariable p.horizontal)
    (horizontalTaumodInterval p.horizontal)
    (horizontal_WCV_taumod_interval_correct p.horizontal) B hB T s v

/-- First conjunct of PVS `WCV_inclusion.WCV_tcpa_inclusion`: every TCPA well-clear
violation is also a `taumod` well-clear violation (`taumod ≤ tcpa` implies `WCV_tcpa → WCV_taumod`). -/
theorem WCV_tcpa_taumod_inclusion (p : WellClearThresholds) :
    WCVInclusion p tcpaTimeVariable (taumodTimeVariable p.horizontal) :=
  WCV_inclusion p tcpaTimeVariable (taumodTimeVariable p.horizontal)
    (tcpa_pre_timevar p.horizontal) (taumod_pre_timevar p.horizontal)
    (taumod_le_tcpa p.horizontal)

end Daidalus

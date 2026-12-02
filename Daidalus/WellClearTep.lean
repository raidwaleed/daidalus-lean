module

public import Daidalus.WellClear
public import Daidalus.HorizontalTep

@[expose] public section

/-!
# Three-dimensional `tep` well-clear instantiation

Independent translation of NASA DAIDALUS `PVS/WellClear/WCV_tep.pvs`,
instantiating the generic three-dimensional theorems in `Daidalus.WellClear`
with the verified horizontal time-to-entry-point (`tep`) detector.
See `SOURCE_MAP.md` and `NOTICE.md`.
-/

namespace Daidalus

/-- Port of PVS `WCV_tep`. -/
def WCVTep (p : WellClearThresholds) (s v : Vec3) : Prop :=
  WCV p (tepTimeVariable p.horizontal) s v

/-- Port of PVS `WCV_tep_symmetric`. -/
theorem WCV_tep_symmetric (p : WellClearThresholds) :
    WCVSymmetric p (tepTimeVariable p.horizontal) :=
  WCV_symmetric p (tepTimeVariable p.horizontal) (tep_symm p.horizontal)

/-- Port of PVS `WCV_tep_local_convexity`. -/
theorem WCV_tep_local_convexity (p : WellClearThresholds) :
    WCVLocallyConvex p (tepTimeVariable p.horizontal) :=
  WCV_locally_convex p (tepTimeVariable p.horizontal)
    ⟨horizontalTepInterval p.horizontal, horizontal_WCV_tep_interval_correct p.horizontal⟩

/-- Port of PVS `WCV_tep_interval`. -/
noncomputable def WCVTepInterval (p : WellClearThresholds) (w : Lookahead)
    (s v : Vec3) : EntryExit w :=
  WCVInterval p (tepTimeVariable p.horizontal) (horizontalTepInterval p.horizontal) w s v

/-- Port of PVS `WCV_tep_interval_correct`. -/
theorem WCV_tep_interval_correct (p : WellClearThresholds) (w : Lookahead)
    (s v : Vec3) (t : ℝ) (ht : w.start ≤ t ∧ t ≤ w.finish) :
    WCVTep p (s + t • v) v ↔ (WCVTepInterval p w s v).Mem t :=
  WCV_interval_correct p (tepTimeVariable p.horizontal)
    (horizontalTepInterval p.horizontal)
    (horizontal_WCV_tep_interval_correct p.horizontal) w s v t ht

/-- Concrete `tep` instantiation of `WCV_interval_sound`. -/
theorem WCV_tep_interval_sound (p : WellClearThresholds) (w : Lookahead) (s v : Vec3) :
    IntervalSoundFor (fun t => WCVTep p (s + t • v) v) (WCVTepInterval p w s v) :=
  WCV_interval_sound p (tepTimeVariable p.horizontal)
    (horizontalTepInterval p.horizontal)
    (horizontal_WCV_tep_interval_sound p.horizontal) w s v

/-- Port of PVS `WCV_tep_detection`. -/
noncomputable def WCVTepDetection (p : WellClearThresholds) (B : ℝ) (hB : 0 ≤ B)
    (T : PositiveHorizon) (s v : Vec3) : Prop :=
  WCVDetection p (tepTimeVariable p.horizontal)
    (horizontalTepInterval p.horizontal) B hB T s v

/-- Port of PVS `WCV_tep_detection_correct` on the source domain `0 ≤ B < T`. -/
theorem WCV_tep_detection_correct (p : WellClearThresholds) (w : Lookahead)
    (s v : Vec3) :
    WCVTepDetection p w.start w.start_nonneg w.horizon s v ↔
      ∃ t : ℝ, (w.start ≤ t ∧ t ≤ w.finish) ∧ WCVTep p (s + t • v) v :=
  WCV_detection_correct p (tepTimeVariable p.horizontal)
    (horizontalTepInterval p.horizontal)
    (horizontal_WCV_tep_interval_correct p.horizontal) w s v

/-- All-window extension of `WCV_tep_detection_correct`. -/
theorem WCV_tep_detection_all_windows_correct (p : WellClearThresholds) (B : ℝ) (hB : 0 ≤ B)
    (T : PositiveHorizon) (s v : Vec3) :
    WCVTepDetection p B hB T s v ↔
      ∃ t : ℝ, (B ≤ t ∧ t ≤ T.val) ∧ WCVTep p (s + t • v) v :=
  WCV_detection_all_windows_correct p (tepTimeVariable p.horizontal)
    (horizontalTepInterval p.horizontal)
    (horizontal_WCV_tep_interval_correct p.horizontal) B hB T s v

end Daidalus

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Daidalus.Interval

@[expose] public section

/-!
# DAIDALUS vertical well-clear violation

An independent Lean 4 translation of the real-valued definitions in
`nasa/daidalus`, `PVS/WellClear/timevars.pvs` and `vertical_WCV.pvs`.
This is a specification proof, not verification of executable flight software.
NASA's notices and source provenance are recorded in `NOTICE.md`.
-/

namespace Daidalus

/-- PVS parameters `TCOA : nnreal` and `ZTHR : posreal`. -/
structure VerticalThresholds where
  time : ℝ
  altitude : ℝ
  time_nonneg : 0 ≤ time
  altitude_pos : 0 < altitude

/-- `timevars.tcoa`: a negative sentinel when the aircraft are not converging. -/
noncomputable def timeToCoaltitude (sz vz : ℝ) : ℝ :=
  if sz * vz < 0 then -(sz / vz) else -1

/-- The predicate is true when vertical well-clear is violated. -/
def verticalWCV (p : VerticalThresholds) (sz vz : ℝ) : Prop :=
  |sz| ≤ p.altitude ∨
    (0 ≤ timeToCoaltitude sz vz ∧ timeToCoaltitude sz vz ≤ p.time)

/-- `vertical_WCV_at`: relative altitude evolves at constant vertical speed. -/
def verticalWCVAt (p : VerticalThresholds) (sz vz r : ℝ) : Prop :=
  verticalWCV p (sz + r * vz) vz

theorem timeToCoaltitude_symm (sz vz : ℝ) :
    timeToCoaltitude (-sz) (-vz) = timeToCoaltitude sz vz := by
  simp [timeToCoaltitude]

/-- Port of PVS `vertical_WCV_symm`. -/
theorem vertical_WCV_symm (p : VerticalThresholds) (sz vz : ℝ) :
    verticalWCV p sz vz ↔ verticalWCV p (-sz) (-vz) := by
  simp [verticalWCV, timeToCoaltitude_symm]

theorem timeToCoaltitude_pos {sz vz : ℝ} (h : sz * vz < 0) :
    0 < timeToCoaltitude sz vz := by
  rw [timeToCoaltitude, ite_eq_left h]
  exact neg_pos.mpr ((div_neg_iff).mpr ((mul_neg_iff).mp h))

theorem verticalWCV_zero_velocity (p : VerticalThresholds) (sz : ℝ) :
    verticalWCV p sz 0 ↔ |sz| ≤ p.altitude := by
  simp [verticalWCV, timeToCoaltitude]

theorem verticalWCV_of_pos (p : VerticalThresholds) (sz vz : ℝ) (hv : 0 < vz) :
    verticalWCV p sz vz ↔
      -max p.altitude (vz * p.time) ≤ sz ∧ sz ≤ p.altitude := by
  have hz := p.altitude_pos
  by_cases hs : sz < 0
  · have hconv : sz * vz < 0 := mul_neg_of_neg_of_pos hs hv
    have hq : 0 ≤ (-sz) / vz := div_nonneg (by linarith) hv.le
    simp only [verticalWCV, timeToCoaltitude, ite_eq_left hconv,
      abs_of_neg hs, ← neg_div, hq, true_and, div_le_iff₀ hv]
    constructor
    · intro h
      constructor
      · rcases h with h | h
        · have := le_max_left p.altitude (vz * p.time)
          linarith
        · have := le_max_right p.altitude (vz * p.time)
          nlinarith
      · linarith
    · intro h
      have hm : -sz ≤ max p.altitude (vz * p.time) := by linarith [h.1]
      rcases le_max_iff.mp hm with h | h
      · exact Or.inl h
      · exact Or.inr (by nlinarith)
  · have hs0 : 0 ≤ sz := le_of_not_gt hs
    have hconv : ¬ sz * vz < 0 := not_lt.mpr (mul_nonneg hs0 hv.le)
    simp only [verticalWCV, timeToCoaltitude, ite_eq_right hconv, abs_of_nonneg hs0]
    constructor
    · intro h
      have hh : sz ≤ p.altitude := by rcases h with h | h; exact h; linarith [h.1]
      exact ⟨by have := le_max_left p.altitude (vz * p.time); linarith, hh⟩
    · intro h
      exact Or.inl h.2

theorem verticalWCV_of_neg (p : VerticalThresholds) (sz vz : ℝ) (hv : vz < 0) :
    verticalWCV p sz vz ↔
      -p.altitude ≤ sz ∧ sz ≤ max p.altitude ((-vz) * p.time) := by
  rw [vertical_WCV_symm p sz vz, verticalWCV_of_pos p (-sz) (-vz) (by linarith)]
  constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]

/-- Port of PVS `vertical_WCV_rewrite`, preserving the zero-speed sentinel. -/
theorem vertical_WCV_rewrite (p : VerticalThresholds) (sz vz : ℝ) :
    verticalWCV p sz vz ↔
      let t := if |sz| ≤ p.altitude then 0 else if vz = 0 then -1 else -(sz / vz)
      0 ≤ t ∧ t ≤ p.time := by
  classical
  by_cases hz : |sz| ≤ p.altitude
  · simp [hz, verticalWCV, p.time_nonneg]
  · by_cases hv : vz = 0
    · simp [hz, hv, verticalWCV_zero_velocity]
    · simp only [verticalWCV, hz, hv, ite_false, false_or]
      by_cases hc : sz * vz < 0
      · simp [timeToCoaltitude, hc]
      · have hsz : sz ≠ 0 := by
          intro heq
          apply hz
          simpa [heq] using p.altitude_pos.le
        have hm : 0 < sz * vz :=
          lt_of_le_of_ne (le_of_not_gt hc) (Ne.symm (mul_ne_zero hsz hv))
        have hq : 0 < sz / vz := (div_pos_iff).mpr ((mul_pos_iff).mp hm)
        simp only [timeToCoaltitude, ite_eq_right hc]
        constructor <;> intro h <;> linarith [h.1]

/-- `ACCoRD.vertical.Theta_H`, with sign made explicit on nonzero velocity. -/
noncomputable def thetaH (height sz vz eps : ℝ) : ℝ :=
  (eps * (if vz < 0 then -1 else 1) * height - sz) / vz

/-- PVS `coalt_entry_exit`; its strict endpoint order is proved below. -/
noncomputable def coaltEntryExit (p : VerticalThresholds) (sz vz : ℝ) : ℝ × ℝ :=
  (thetaH (max p.altitude (|vz| * p.time)) sz vz (-1),
   thetaH p.altitude sz vz 1)

/-- Port of PVS `coalt_entry_exit_def`, including negative observation times. -/
theorem coalt_entry_exit_def (p : VerticalThresholds) (sz vz r : ℝ) (hv : vz ≠ 0) :
    verticalWCVAt p sz vz r ↔
      (coaltEntryExit p sz vz).1 ≤ r ∧ r ≤ (coaltEntryExit p sz vz).2 := by
  rcases lt_or_gt_of_ne hv with hv | hv
  · rw [verticalWCVAt, verticalWCV_of_neg p _ vz hv]
    simp only [coaltEntryExit, thetaH, ite_eq_left hv, abs_of_neg hv,
      neg_mul_neg, one_mul, mul_one, neg_one_mul,
      div_le_iff_of_neg hv, le_div_iff_of_neg hv]
    constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  · rw [verticalWCVAt, verticalWCV_of_pos p _ vz hv]
    simp only [coaltEntryExit, thetaH, ite_eq_right (not_lt.mpr hv.le), abs_of_pos hv,
      one_mul, mul_one, neg_one_mul,
      div_le_iff₀ hv, le_div_iff₀ hv]
    constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]

/-- Discharges the strict-order subtype obligation of PVS `coalt_entry_exit`. -/
theorem coalt_entry_exit_lt (p : VerticalThresholds) (sz vz : ℝ) (hv : vz ≠ 0) :
    (coaltEntryExit p sz vz).1 < (coaltEntryExit p sz vz).2 := by
  have hz := p.altitude_pos
  have hm := le_max_left p.altitude (|vz| * p.time)
  rcases lt_or_gt_of_ne hv with hv | hv
  · simp only [coaltEntryExit, thetaH, ite_eq_left hv, neg_mul_neg,
      one_mul, mul_one, neg_one_mul]
    apply div_lt_div_of_neg_of_lt hv
    linarith
  · simp only [coaltEntryExit, thetaH, ite_eq_right (not_lt.mpr hv.le),
      one_mul, mul_one, neg_one_mul]
    apply div_lt_div_of_pos_right _ hv
    linarith

/-- PVS `vertical_WCV_interval`, with the original bounded endpoint representation. -/
noncomputable def verticalInterval (p : VerticalThresholds) (w : Lookahead)
    (sz vz : ℝ) : EntryExit w := by
  classical
  exact if vz = 0 then
    if |sz| ≤ p.altitude then EntryExit.whole w else EntryExit.empty w
  else
    let ce := coaltEntryExit p sz vz
    if ho : w.finish < ce.1 ∨ ce.2 < w.start then EntryExit.empty w
    else
      { entry := max w.start ce.1
        exit := min w.finish ce.2
        entry_bounds := ⟨le_max_left _ _, max_le w.valid.le (le_of_not_gt (fun h => ho (Or.inl h)))⟩
        exit_bounds := ⟨le_min w.valid.le (le_of_not_gt (fun h => ho (Or.inr h))), min_le_left _ _⟩ }

/-- Port of PVS `vertical_WCV_interval_def`: exact membership, including endpoints. -/
theorem vertical_WCV_interval_def (p : VerticalThresholds) (w : Lookahead)
    (sz vz r : ℝ) (hr : w.start ≤ r ∧ r ≤ w.finish) :
    verticalWCVAt p sz vz r ↔ (verticalInterval p w sz vz).Mem r := by
  classical
  by_cases hv : vz = 0
  · subst vz
    by_cases hz : |sz| ≤ p.altitude
    · simp [verticalInterval, hz, verticalWCVAt, verticalWCV_zero_velocity,
        EntryExit.whole, EntryExit.Mem, hr.1, hr.2]
    · simp [verticalInterval, hz, verticalWCVAt, verticalWCV_zero_velocity,
        EntryExit.not_mem_empty]
  · rw [coalt_entry_exit_def p sz vz r hv]
    by_cases ho : w.finish < (coaltEntryExit p sz vz).1 ∨
        (coaltEntryExit p sz vz).2 < w.start
    · simp only [verticalInterval, ite_eq_right hv, dite_eq_left ho,
        EntryExit.not_mem_empty, iff_false]
      intro h
      rcases ho with ho | ho <;> linarith [h.1, h.2, hr.1, hr.2]
    · simp only [verticalInterval, ite_eq_right hv, dite_eq_right ho,
        EntryExit.Mem, max_le_iff, le_min_iff]
      constructor
      · intro h
        exact ⟨⟨hr.1, h.1⟩, hr.2, h.2⟩
      · intro h
        exact ⟨h.1.2, h.2.2⟩

/-- The computed vertical interval is nonempty exactly when a violation occurs. -/
theorem vertical_detection_correct (p : VerticalThresholds) (w : Lookahead)
    (sz vz : ℝ) :
    (verticalInterval p w sz vz).Nonempty ↔
      ∃ r : ℝ, w.start ≤ r ∧ r ≤ w.finish ∧ verticalWCVAt p sz vz r := by
  rw [EntryExit.nonempty_def]
  constructor
  · rintro ⟨r, hstart, hfinish, hmem⟩
    exact ⟨r, hstart, hfinish,
      (vertical_WCV_interval_def p w sz vz r ⟨hstart, hfinish⟩).mpr hmem⟩
  · rintro ⟨r, hstart, hfinish, hwcv⟩
    exact ⟨r, hstart, hfinish,
      (vertical_WCV_interval_def p w sz vz r ⟨hstart, hfinish⟩).mp hwcv⟩

end Daidalus

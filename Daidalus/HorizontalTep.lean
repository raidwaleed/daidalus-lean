module

public import Daidalus.HorizontalInterval

@[expose] public section

/-!
# Horizontal time-to-entry-point (`tep`) well-clear detector

Independent real-valued translation of NASA DAIDALUS `PVS/WellClear/horizontal_WCV_tep.pvs`.
See `SOURCE_MAP.md` and `NOTICE.md`.
-/

namespace Daidalus

@[simp] theorem det_neg_neg (s v : Vec2) : det (-s) (-v) = det s v := by
  unfold det
  change (-s.1) * (-v.2) - (-s.2) * (-v.1) = s.1 * v.2 - s.2 * v.1
  ring

@[simp] theorem det_advance (s v : Vec2) (t : ℝ) : det (s + t • v) v = det s v := by
  unfold det
  change (s.1 + t * v.1) * v.2 - (s.2 + t * v.2) * v.1 = s.1 * v.2 - s.2 * v.1
  ring

@[simp] theorem horizontalDelta_neg_neg (p : HorizontalThresholds) (s v : Vec2) :
    horizontalDelta p (-s) (-v) = horizontalDelta p s v := by
  simp [horizontalDelta]

@[simp] theorem horizontalDelta_advance (p : HorizontalThresholds) (s v : Vec2) (t : ℝ) :
    horizontalDelta p (s + t • v) v = horizontalDelta p s v := by
  simp [horizontalDelta]

@[simp] theorem thetaD_neg_neg (p : HorizontalThresholds) (s v : Vec2) (eps : ℝ) :
    thetaD p (-s) (-v) eps = thetaD p s v eps := by
  simp [thetaD]

theorem thetaD_advance (p : HorizontalThresholds) (s v : Vec2) (t eps : ℝ) (hv : v ≠ 0) :
    thetaD p (s + t • v) v eps = thetaD p s v eps - t := by
  unfold thetaD
  rw [dot_advance, horizontalDelta_advance]
  field_simp [ne_of_gt (sqNorm_pos hv)]
  ring

/-- PVS `horizontal_WCV_tep.tep`. -/
noncomputable def tep (p : HorizontalThresholds) (s v : Vec2) : ℝ :=
  if dot s v < 0 ∧ 0 ≤ horizontalDelta p s v then thetaD p s v (-1) else -1

/-- Port of the PVS `tep_timevar` subtype judgement. -/
theorem tep_timevar (p : HorizontalThresholds) (s v : Vec2) (h : 0 < dot s v) :
    tep p s v < 0 := by
  have hn : ¬ (dot s v < 0 ∧ 0 ≤ horizontalDelta p s v) := fun hc => not_lt.mpr h.le hc.1
  simp [tep, hn]

noncomputable def tepTimeVariable (p : HorizontalThresholds) : TimeVariable :=
  ⟨tep p, tep_timevar p⟩

/-- Port of PVS `horizontal_WCV_tep.pre_Delta_ge_0`. -/
theorem pre_Delta_ge_0 (p : HorizontalThresholds) (s v : Vec2) (hp : preLe p s v) :
    0 ≤ horizontalDelta p s v := by
  have hv : v ≠ 0 := velocity_ne_zero_of_dot_ne_zero (ne_of_lt hp.1)
  have hmiss : sqNorm (s + horizontalTCA s v • v) ≤ p.distance ^ 2 := by
    simpa only [tcpa_eq_horizontalTCA] using hp.2.2
  exact (horizontalDelta_nonneg_iff p s v hv).mpr hmiss

/-- Port of the PVS `tep_pre_timevar` subtype judgement. -/
theorem tep_pre_timevar (p : HorizontalThresholds) :
    preTimeVariable p (tepTimeVariable p) := by
  intro s v hp
  have hd := pre_Delta_ge_0 p s v hp
  have hv : v ≠ 0 := velocity_ne_zero_of_dot_ne_zero (ne_of_lt hp.1)
  have ha := sqNorm_pos hv
  have hcond : dot s v < 0 ∧ 0 ≤ horizontalDelta p s v := ⟨hp.1, hd⟩
  change 0 < tep p s v
  unfold tep
  rw [ite_eq_left hcond]
  unfold thetaD
  have hlt : horizontalDelta p s v < (dot s v) ^ 2 := by
    rw [horizontalDelta_equiv]
    nlinarith [hp.2.1]
  have hsq := Real.sq_sqrt hd
  have hr := Real.sqrt_nonneg (horizontalDelta p s v)
  have hnum : 0 < -dot s v + (-1) * Real.sqrt (horizontalDelta p s v) := by
    nlinarith [hp.1]
  exact div_pos hnum ha

/-- Port of PVS `horizontal_WCV_tep.tep_symm`. -/
theorem tep_symm (p : HorizontalThresholds) : (tepTimeVariable p).Symmetric := by
  intro s v
  change tep p s v = tep p (-s) (-v)
  simp [tep]

/-- Port of PVS `horizontal_WCV_tep`. -/
def horizontalWCVTep (p : HorizontalThresholds) (s v : Vec2) : Prop :=
  horizontalWCV p (tepTimeVariable p) s v

/-- Port of PVS `horizontal_WCV_tep_symm`. -/
theorem horizontal_WCV_tep_symm (p : HorizontalThresholds) (s v : Vec2) :
    horizontalWCVTep p s v ↔ horizontalWCVTep p (-s) (-v) :=
  horizontal_WCV_symm p (tepTimeVariable p) (tep_symm p) s v

/-- Port of PVS `horizontal_WCV_tep_def`. -/
def horizontalWCVTepDef (p : HorizontalThresholds) (s v : Vec2) : Prop :=
  sqNorm s ≤ p.distance ^ 2 ∨
    (sqNorm v ≠ 0 ∧ 0 ≤ horizontalDelta p s v ∧
      sqNorm (s + horizontalTCA s v • v) ≤ p.distance ^ 2 ∧
      dot s v ≤ 0 ∧ thetaD p s v (-1) ≤ p.time)

/-- Port of PVS `horizontal_WCV_tep_rew`. -/
theorem horizontal_WCV_tep_rew (p : HorizontalThresholds) (s v : Vec2) :
    horizontalWCVTep p s v ↔
      (sqNorm s ≤ p.distance ^ 2 ∨
        (dot s v < 0 ∧ sqNorm (s + horizontalTCA s v • v) ≤ p.distance ^ 2 ∧
          thetaD p s v (-1) ≤ p.time)) := by
  constructor
  · intro hw
    by_cases hins : sqNorm s ≤ p.distance ^ 2
    · exact Or.inl hins
    · have hc := horizontalWCV_converging p (tepTimeVariable p) s v hins hw
      rcases hw with h | ⟨hmiss, _, htime⟩
      · exact False.elim (hins h)
      · have hp : preLe p s v := ⟨hc, lt_of_not_ge hins, hmiss⟩
        have hd := pre_Delta_ge_0 p s v hp
        have htep : tepTimeVariable p s v = thetaD p s v (-1) := by
          change tep p s v = thetaD p s v (-1)
          simp [tep, hc, hd]
        exact Or.inr ⟨hc, by simpa only [tcpa_eq_horizontalTCA] using hmiss, htep ▸ htime⟩
  · rintro (h | ⟨hc, hmiss, htime⟩)
    · exact Or.inl h
    · by_cases hins : sqNorm s ≤ p.distance ^ 2
      · exact Or.inl hins
      · have hp : preLe p s v :=
          ⟨hc, lt_of_not_ge hins, by simpa only [tcpa_eq_horizontalTCA] using hmiss⟩
        have hd := pre_Delta_ge_0 p s v hp
        have hpos := tep_pre_timevar p s v hp
        have htep : tepTimeVariable p s v = thetaD p s v (-1) := by
          change tep p s v = thetaD p s v (-1)
          simp [tep, hc, hd]
        exact Or.inr ⟨by simpa only [tcpa_eq_horizontalTCA] using hmiss,
          hpos.le, htep.symm ▸ htime⟩

/-- Port of PVS `horizontal_WCV_tep_eq`. -/
theorem horizontal_WCV_tep_eq (p : HorizontalThresholds) (s v : Vec2) :
    horizontalWCVTep p s v ↔ horizontalWCVTepDef p s v := by
  rw [horizontal_WCV_tep_rew]
  unfold horizontalWCVTepDef
  constructor
  · rintro (h | ⟨hc, hmiss, htime⟩)
    · exact Or.inl h
    · have hv : v ≠ 0 := velocity_ne_zero_of_dot_ne_zero (ne_of_lt hc)
      have hd := (horizontalDelta_nonneg_iff p s v hv).mpr hmiss
      exact Or.inr ⟨ne_of_gt (sqNorm_pos hv), hd, hmiss, hc.le, htime⟩
  · rintro (h | ⟨_, _, hmiss, hdot, htime⟩)
    · exact Or.inl h
    · by_cases hins : sqNorm s ≤ p.distance ^ 2
      · exact Or.inl hins
      · have hn : dot s v ≠ 0 := by
          intro hz
          have ht : horizontalTCA s v = 0 := by simp [horizontalTCA, hz]
          simp only [ht, zero_smul, add_zero] at hmiss
          exact hins hmiss
        exact Or.inr ⟨lt_of_le_of_ne hdot hn, hmiss, htime⟩

/-- Unbounded characterization of `horizontalWCVTep` for nonzero relative velocity. -/
theorem horizontal_tep_unbounded (p : HorizontalThresholds) (s v : Vec2)
    (t : ℝ) (hv : v ≠ 0) :
    horizontalWCVTep p (s + t • v) v ↔
      0 ≤ horizontalDelta p s v ∧
      thetaD p s v (-1) - p.time ≤ t ∧
      t ≤ thetaD p s v 1 := by
  rw [horizontal_WCV_tep_rew, horizontal_proximity_iff p s v t hv,
    dot_advance_neg_iff s v t hv, closest_point_advance s v t hv,
    ← horizontalDelta_nonneg_iff p s v hv, thetaD_advance p s v t (-1) hv]
  have hk := thetaD_brackets_tca p s v hv
  have ht := p.time_nonneg
  constructor
  · rintro (⟨hd, hlo, hhi⟩ | ⟨hconv, hd, htime⟩)
    · exact ⟨hd, by linarith, hhi⟩
    · exact ⟨hd, by linarith, le_trans hconv.le hk.2⟩
  · rintro ⟨hd, hlo, hhi⟩
    by_cases hprox : thetaD p s v (-1) ≤ t
    · exact Or.inl ⟨hd, hprox, hhi⟩
    · exact Or.inr ⟨lt_of_lt_of_le (lt_of_not_ge hprox) hk.1, hd, by linarith⟩

theorem horizontalWCVTep_zero_velocity (p : HorizontalThresholds) (s : Vec2) :
    horizontalWCVTep p s 0 ↔ sqNorm s ≤ p.distance ^ 2 := by
  rw [horizontal_WCV_tep_rew]
  simp

theorem horizontal_tep_no_future_diverging (p : HorizontalThresholds) (s v : Vec2)
    (t : ℝ) (ht : 0 ≤ t) (hout : ¬ sqNorm s ≤ p.distance ^ 2) (hb : 0 < dot s v) :
    ¬ horizontalWCVTep p (s + t • v) v := by
  rw [horizontal_WCV_tep_rew]
  have hgrowth := mul_nonneg (by linarith : 0 ≤ 2 * t) hb.le
  have hquad := mul_nonneg (sq_nonneg t) (sqNorm_nonneg v)
  have hdot := mul_nonneg ht (sqNorm_nonneg v)
  rintro (h | h)
  · rw [sqNorm_advance] at h
    linarith
  · rw [dot_advance] at h
    linarith [h.1]

/-- Literal endpoint translation of PVS `horizontal_WCV_tep_interval`. -/
noncomputable def horizontalTepRawInterval (p : HorizontalThresholds) (T : ℝ)
    (s v : Vec2) : ℝ × ℝ :=
  if sqNorm v = 0 ∧ sqNorm s ≤ p.distance ^ 2 then (0, T)
  else if sqNorm v = 0 then (T, 0)
  else if sqNorm s ≤ p.distance ^ 2 then (0, min T (thetaD p s v 1))
  else if 0 < dot s v ∨ horizontalDelta p s v < 0 ∨ T < thetaD p s v (-1) - p.time then (T, 0)
  else (max 0 (thetaD p s v (-1) - p.time), min T (thetaD p s v 1))

theorem horizontal_tep_raw_def (p : HorizontalThresholds) (T : ℝ) (hT : 0 < T)
    (s v : Vec2) (t : ℝ) (ht : 0 ≤ t ∧ t ≤ T) :
    horizontalWCVTep p (s + t • v) v ↔
      (horizontalTepRawInterval p T s v).1 ≤ t ∧
      t ≤ (horizontalTepRawInterval p T s v).2 := by
  classical
  have hempty : ¬ (T ≤ t ∧ t ≤ 0) := by rintro ⟨h₁, h₂⟩; linarith
  by_cases hv : v = 0
  · subst v
    by_cases hs : sqNorm s ≤ p.distance ^ 2
    · simp [horizontalTepRawInterval, hs, horizontalWCVTep_zero_velocity, ht.1, ht.2]
    · simp [horizontalTepRawInterval, hs, horizontalWCVTep_zero_velocity, hempty]
  · have ha_ne : sqNorm v ≠ 0 := ne_of_gt (sqNorm_pos hv)
    unfold horizontalTepRawInterval
    rw [ite_eq_right (fun h => ha_ne h.1), ite_eq_right ha_ne]
    by_cases hs : sqNorm s ≤ p.distance ^ 2
    · rw [ite_eq_left hs, horizontal_tep_unbounded p s v t hv]
      have hzero := (horizontal_proximity_iff p s v 0 hv).mp (by simpa using hs)
      have hlo : thetaD p s v (-1) - p.time ≤ 0 := by linarith [hzero.2.1, p.time_nonneg]
      change (_ ∧ _ ∧ _) ↔ 0 ≤ t ∧ t ≤ min T (thetaD p s v 1)
      rw [le_min_iff]
      constructor
      · rintro ⟨_, _, hhi⟩; exact ⟨ht.1, ht.2, hhi⟩
      · rintro ⟨_, _, hhi⟩; exact ⟨hzero.1, le_trans hlo ht.1, hhi⟩
    · rw [ite_eq_right hs]
      by_cases hbad : 0 < dot s v ∨ horizontalDelta p s v < 0 ∨ T < thetaD p s v (-1) - p.time
      · rw [ite_eq_left hbad]
        apply iff_of_false _ hempty
        rcases hbad with hb | hd | hlate
        · exact horizontal_tep_no_future_diverging p s v t ht.1 hs hb
        · rw [horizontal_tep_unbounded p s v t hv]
          rintro ⟨hd', _, _⟩
          linarith
        · rw [horizontal_tep_unbounded p s v t hv]
          rintro ⟨_, hlo, _⟩
          linarith [ht.2]
      · rw [ite_eq_right hbad, horizontal_tep_unbounded p s v t hv]
        have hbad1 := not_or.mp hbad
        have hbad2 := not_or.mp hbad1.2
        have hd : 0 ≤ horizontalDelta p s v := le_of_not_gt hbad2.1
        change (_ ∧ _ ∧ _) ↔ max 0 (thetaD p s v (-1) - p.time) ≤ t ∧ t ≤ min T (thetaD p s v 1)
        rw [max_le_iff, le_min_iff]
        constructor
        · rintro ⟨_, hlo, hhi⟩; exact ⟨⟨ht.1, hlo⟩, ht.2, hhi⟩
        · rintro ⟨⟨_, hlo⟩, _, hhi⟩; exact ⟨hd, hlo, hhi⟩

theorem horizontal_tep_raw_bounds (p : HorizontalThresholds) (T : ℝ) (hT : 0 < T)
    (s v : Vec2) :
    (0 ≤ (horizontalTepRawInterval p T s v).1 ∧
      (horizontalTepRawInterval p T s v).1 ≤ T) ∧
    (0 ≤ (horizontalTepRawInterval p T s v).2 ∧
      (horizontalTepRawInterval p T s v).2 ≤ T) := by
  classical
  by_cases hv : v = 0
  · subst v
    by_cases hs : sqNorm s ≤ p.distance ^ 2 <;>
      simp [horizontalTepRawInterval, hs, hT.le]
  · have ha_ne : sqNorm v ≠ 0 := ne_of_gt (sqNorm_pos hv)
    unfold horizontalTepRawInterval
    rw [ite_eq_right (fun h => ha_ne h.1), ite_eq_right ha_ne]
    by_cases hs : sqNorm s ≤ p.distance ^ 2
    · rw [ite_eq_left hs]
      have hzero := (horizontal_proximity_iff p s v 0 hv).mp (by simpa using hs)
      exact ⟨⟨le_rfl, hT.le⟩, ⟨le_min hT.le hzero.2.2, min_le_left _ _⟩⟩
    · rw [ite_eq_right hs]
      by_cases hbad : 0 < dot s v ∨ horizontalDelta p s v < 0 ∨ T < thetaD p s v (-1) - p.time
      · rw [ite_eq_left hbad]
        exact ⟨⟨hT.le, le_rfl⟩, ⟨le_rfl, hT.le⟩⟩
      · rw [ite_eq_right hbad]
        have hbad1 := not_or.mp hbad
        have hbad2 := not_or.mp hbad1.2
        have hdot : dot s v ≤ 0 := le_of_not_gt hbad1.1
        have hleT : thetaD p s v (-1) - p.time ≤ T := le_of_not_gt hbad2.2
        have hk : 0 ≤ horizontalTCA s v :=
          div_nonneg (neg_nonneg.mpr hdot) (sqNorm_nonneg v)
        have hx := le_trans hk (thetaD_brackets_tca p s v hv).2
        exact ⟨⟨le_max_left _ _, max_le hT.le hleT⟩,
          ⟨le_min hT.le hx, min_le_left _ _⟩⟩

/-- Typed translation of PVS `horizontal_WCV_tep_interval`. -/
noncomputable def horizontalTepInterval (p : HorizontalThresholds) (T : PositiveHorizon)
    (s v : Vec2) : EntryExit (Lookahead.fromZero T) :=
  let r := horizontalTepRawInterval p T.val s v
  let hb := horizontal_tep_raw_bounds p T.val T.property s v
  ⟨r.1, r.2, hb.1, hb.2⟩

/-- Port of PVS `horizontal_WCV_tep_interval_def`. -/
theorem horizontal_WCV_tep_interval_def (p : HorizontalThresholds) (T : PositiveHorizon)
    (s v : Vec2) (t : ℝ) (ht : 0 ≤ t ∧ t ≤ T.val) :
    horizontalWCVTep p (s + t • v) v ↔ (horizontalTepInterval p T s v).Mem t :=
  horizontal_tep_raw_def p T.val T.property s v t ht

/-- Port of PVS `horizontal_WCV_tep_interval_correct`. -/
theorem horizontal_WCV_tep_interval_correct (p : HorizontalThresholds) :
    horizontalIntervalCorrect p (tepTimeVariable p) (horizontalTepInterval p) := by
  intro T s v t ht
  exact horizontal_WCV_tep_interval_def p T s v t ht

/-- Port of PVS `horizontal_WCV_tep_interval_sound`. -/
theorem horizontal_WCV_tep_interval_sound (p : HorizontalThresholds) :
    horizontalIntervalSound p (tepTimeVariable p) (horizontalTepInterval p) :=
  horizontal_interval_correct_is_sound p (tepTimeVariable p) (horizontalTepInterval p)
    (horizontal_WCV_tep_interval_correct p)

end Daidalus

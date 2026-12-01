module

public import Daidalus.Vertical
public import Daidalus.HorizontalInterval

@[expose] public section

/-!
# Three-dimensional well-clear composition

Independent translation of NASA DAIDALUS `PVS/WellClear/WCV.pvs`.
The composition retains the original vertical-first branch structure and the
generic horizontal correctness/soundness interfaces. See `SOURCE_MAP.md`.
-/

namespace Daidalus

/-- PVS `Vect3`, represented by its horizontal pair and vertical coordinate. -/
abbrev Vec3 := Vec2 × ℝ

/-- The four PVS thresholds, retaining their original sign constraints. -/
structure WellClearThresholds where
  horizontal : HorizontalThresholds
  vertical : VerticalThresholds

/-- PVS `WCV`: both the horizontal and vertical warning conditions hold. -/
def WCV (p : WellClearThresholds) (f : TimeVariable) (s v : Vec3) : Prop :=
  horizontalWCV p.horizontal f s.1 v.1 ∧ verticalWCV p.vertical s.2 v.2

def WCVSymmetric (p : WellClearThresholds) (f : TimeVariable) : Prop :=
  ∀ s v, WCV p f s v ↔ WCV p f (-s) (-v)

def WCVInclusion (p : WellClearThresholds) (f g : TimeVariable) : Prop :=
  ∀ s v, WCV p f s v → WCV p g s v

/-- Port of PVS `WCV_symmetric`. -/
theorem WCV_symmetric (p : WellClearThresholds) (f : TimeVariable)
    (hf : f.Symmetric) : WCVSymmetric p f := by
  intro s v
  exact and_congr (horizontal_WCV_symm p.horizontal f hf s.1 v.1)
    (vertical_WCV_symm p.vertical s.2 v.2)

/-- Port of PVS `WCV_inclusion_trans`. -/
theorem WCV_inclusion_trans (p : WellClearThresholds) (f g h : TimeVariable)
    (hfg : WCVInclusion p f g) (hgh : WCVInclusion p g h) : WCVInclusion p f h := by
  intro s v hw
  exact hgh s v (hfg s v hw)

/-- Port of PVS `WCV_inclusion`, preserving the source's reversed time-variable order. -/
theorem WCV_inclusion (p : WellClearThresholds) (f g : TimeVariable)
    (hf : preTimeVariable p.horizontal f) (hg : preTimeVariable p.horizontal g)
    (hgf : timeVariableLE p.horizontal g f) : WCVInclusion p f g := by
  intro s v hw
  exact ⟨horizontal_WCV_incl p.horizontal g f hg hf hgf s.1 v.1 hw.1, hw.2⟩

namespace EntryExit

def singleton (w : Lookahead) (t : ℝ) (ht : w.start ≤ t ∧ t ≤ w.finish) : EntryExit w :=
  ⟨t, t, ht, ht⟩

theorem mem_bounds {w : Lookahead} (ee : EntryExit w) (t : ℝ) (ht : ee.Mem t) :
    w.start ≤ t ∧ t ≤ w.finish :=
  ⟨le_trans ee.entry_bounds.1 ht.1, le_trans ht.2 ee.exit_bounds.2⟩

def positiveDuration {w : Lookahead} (ee : EntryExit w) (h : ee.entry < ee.exit) :
    PositiveHorizon := ⟨ee.exit - ee.entry, sub_pos.mpr h⟩

/-- Add the vertical entry time back to the horizontal detector's relative endpoints. -/
def shiftInside {w : Lookahead} (ve : EntryExit w) (hd : ve.entry < ve.exit)
    (ni : EntryExit (Lookahead.fromZero (ve.positiveDuration hd))) : EntryExit w where
  entry := ni.entry + ve.entry
  exit := ni.exit + ve.entry
  entry_bounds := by
    have h₀ : 0 ≤ ni.entry := ni.entry_bounds.1
    have h₁ : ni.entry ≤ ve.exit - ve.entry := ni.entry_bounds.2
    constructor <;> linarith [ve.entry_bounds.1, ve.exit_bounds.2]
  exit_bounds := by
    have h₀ : 0 ≤ ni.exit := ni.exit_bounds.1
    have h₁ : ni.exit ≤ ve.exit - ve.entry := ni.exit_bounds.2
    constructor <;> linarith [ve.entry_bounds.1, ve.exit_bounds.2]

theorem shiftInside_mem {w : Lookahead} (ve : EntryExit w) (hd : ve.entry < ve.exit)
    (ni : EntryExit (Lookahead.fromZero (ve.positiveDuration hd))) (t : ℝ) :
    (ve.shiftInside hd ni).Mem t ↔ ni.Mem (t - ve.entry) := by
  change (ni.entry + ve.entry ≤ t ∧ t ≤ ni.exit + ve.entry) ↔
    ni.entry ≤ t - ve.entry ∧ t - ve.entry ≤ ni.exit
  constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]

end EntryExit

theorem horizontal_advance_from (s v : Vec2) (a t : ℝ) :
    (s + a • v) + (t - a) • v = s + t • v := by
  ext <;> simp [smul_eq_mul] <;> ring

/-- The exact PVS `WCV_interval` branches, parameterized by its vertical interval. -/
noncomputable def assembleWCVInterval (p : HorizontalThresholds) (f : TimeVariable)
    (hi : HorizontalInterval) (w : Lookahead) (s v : Vec2) (ve : EntryExit w) :
    EntryExit w := by
  classical
  exact if hr : ve.exit < ve.entry then EntryExit.empty w
    else if hone : ve.entry = ve.exit ∧ horizontalWCV p f (s + ve.entry • v) v then
      EntryExit.singleton w ve.entry ve.entry_bounds
    else if he : ve.entry = ve.exit then EntryExit.empty w
    else
      let hd : ve.entry < ve.exit := lt_of_le_of_ne (le_of_not_gt hr) he
      ve.shiftInside hd (hi (ve.positiveDuration hd) (s + ve.entry • v) v)

/-- PVS `WCV_interval`: compute the vertical interval and run the horizontal
detector only on its positive-duration portion, retaining singleton cases. -/
noncomputable def WCVInterval (p : WellClearThresholds) (f : TimeVariable)
    (hi : HorizontalInterval) (w : Lookahead) (s v : Vec3) : EntryExit w :=
  assembleWCVInterval p.horizontal f hi w s.1 v.1 (verticalInterval p.vertical w s.2 v.2)

theorem assembleWCVInterval_correct (p : HorizontalThresholds) (f : TimeVariable)
    (hi : HorizontalInterval) (hc : horizontalIntervalCorrect p f hi) (w : Lookahead)
    (s v : Vec2) (ve : EntryExit w) (t : ℝ) :
    (horizontalWCV p f (s + t • v) v ∧ ve.Mem t) ↔
      (assembleWCVInterval p f hi w s v ve).Mem t := by
  classical
  by_cases hr : ve.exit < ve.entry
  · have ho : assembleWCVInterval p f hi w s v ve = EntryExit.empty w := by
      simp [assembleWCVInterval, hr]
    rw [ho]
    apply iff_of_false _ (EntryExit.not_mem_empty w t)
    rintro ⟨_, h₁, h₂⟩
    linarith
  · by_cases he : ve.entry = ve.exit
    · by_cases hh : horizontalWCV p f (s + ve.entry • v) v
      · have hone : ve.entry = ve.exit ∧ horizontalWCV p f (s + ve.entry • v) v := ⟨he, hh⟩
        have ho : assembleWCVInterval p f hi w s v ve =
            EntryExit.singleton w ve.entry ve.entry_bounds := by
          simp only [assembleWCVInterval, dite_eq_right hr, dite_eq_left hone]
        rw [ho]
        change (_ ∧ ve.entry ≤ t ∧ t ≤ ve.exit) ↔ ve.entry ≤ t ∧ t ≤ ve.entry
        constructor
        · rintro ⟨_, h₁, h₂⟩
          exact ⟨h₁, by linarith⟩
        · rintro ⟨h₁, h₂⟩
          have ht : t = ve.entry := by linarith
          subst t
          exact ⟨hh, le_rfl, by linarith⟩
      · have hn : ¬ (ve.entry = ve.exit ∧ horizontalWCV p f (s + ve.entry • v) v) :=
          fun h => hh h.2
        have ho : assembleWCVInterval p f hi w s v ve = EntryExit.empty w := by
          simp only [assembleWCVInterval, dite_eq_right hr, dite_eq_right hn, dite_eq_left he]
        rw [ho]
        apply iff_of_false _ (EntryExit.not_mem_empty w t)
        rintro ⟨hw, h₁, h₂⟩
        have ht : t = ve.entry := by linarith
        exact hh (ht ▸ hw)
    · have hn : ¬ (ve.entry = ve.exit ∧ horizontalWCV p f (s + ve.entry • v) v) :=
        fun h => he h.1
      let hd : ve.entry < ve.exit := lt_of_le_of_ne (le_of_not_gt hr) he
      let duration := ve.positiveDuration hd
      let ni := hi duration (s + ve.entry • v) v
      have ho : assembleWCVInterval p f hi w s v ve = ve.shiftInside hd ni := by
        simp only [assembleWCVInterval, dite_eq_right hr, dite_eq_right hn, dite_eq_right he]
        rfl
      rw [ho, EntryExit.shiftInside_mem]
      constructor
      · rintro ⟨hw, hv⟩
        have ht : 0 ≤ t - ve.entry ∧ t - ve.entry ≤ duration.val := by
          change 0 ≤ t - ve.entry ∧ t - ve.entry ≤ ve.exit - ve.entry
          constructor <;> linarith [hv.1, hv.2]
        have hc' := hc duration (s + ve.entry • v) v (t - ve.entry) ht
        rw [horizontal_advance_from] at hc'
        exact hc'.mp hw
      · intro hm
        have ht : 0 ≤ t - ve.entry ∧ t - ve.entry ≤ duration.val :=
          ni.mem_bounds (t - ve.entry) hm
        have hc' := hc duration (s + ve.entry • v) v (t - ve.entry) ht
        rw [horizontal_advance_from] at hc'
        have hupper : t - ve.entry ≤ ve.exit - ve.entry := ht.2
        exact ⟨hc'.mpr hm, by constructor <;> linarith [ht.1, hupper]⟩

theorem WCV_at_vertical_interval (p : WellClearThresholds) (f : TimeVariable)
    (w : Lookahead) (s v : Vec3) (t : ℝ) (ht : w.start ≤ t ∧ t ≤ w.finish) :
    WCV p f (s + t • v) v ↔
      horizontalWCV p.horizontal f (s.1 + t • v.1) v.1 ∧
        (verticalInterval p.vertical w s.2 v.2).Mem t := by
  change (horizontalWCV p.horizontal f (s.1 + t • v.1) v.1 ∧
    verticalWCVAt p.vertical s.2 v.2 t) ↔ _
  rw [vertical_WCV_interval_def p.vertical w s.2 v.2 t ht]

/-- Port of PVS `WCV_interval_correct`, for any correct horizontal interval algorithm. -/
theorem WCV_interval_correct (p : WellClearThresholds) (f : TimeVariable)
    (hi : HorizontalInterval) (hc : horizontalIntervalCorrect p.horizontal f hi)
    (w : Lookahead) (s v : Vec3) (t : ℝ) (ht : w.start ≤ t ∧ t ≤ w.finish) :
    WCV p f (s + t • v) v ↔ (WCVInterval p f hi w s v).Mem t := by
  rw [WCV_at_vertical_interval p f w s v t ht]
  exact assembleWCVInterval_correct p.horizontal f hi hc w s.1 v.1
    (verticalInterval p.vertical w s.2 v.2) t

/-- The source's interval soundness clauses, applied to an arbitrary time predicate. -/
def IntervalSoundFor {w : Lookahead} (pred : ℝ → Prop) (ee : EntryExit w) : Prop :=
  (ee.Nonempty → ∀ t, (w.start ≤ t ∧ t ≤ w.finish) →
    (((t < ee.entry ∨ ee.exit < t) → ¬ pred t) ∧
      ((t = ee.entry ∨ t = ee.exit) → pred t))) ∧
  ((∃ t, (w.start ≤ t ∧ t ≤ w.finish) ∧ pred t) → ee.Nonempty)

theorem intervalSoundFor_of_correct {w : Lookahead} (pred : ℝ → Prop) (ee : EntryExit w)
    (hc : ∀ t, (w.start ≤ t ∧ t ≤ w.finish) → (pred t ↔ ee.Mem t)) :
    IntervalSoundFor pred ee := by
  constructor
  · intro hn t ht
    constructor
    · intro hout hw
      have hm := (hc t ht).mp hw
      rcases hout with hout | hout <;> linarith [hm.1, hm.2]
    · intro hedge
      apply (hc t ht).mpr
      rcases hedge with he | he
      · rw [he]
        exact ⟨le_rfl, hn⟩
      · rw [he]
        exact ⟨hn, le_rfl⟩
  · rintro ⟨t, ht, hw⟩
    have hm := (hc t ht).mp hw
    exact le_trans hm.1 hm.2

theorem intervalSoundFor_empty (w : Lookahead) (pred : ℝ → Prop)
    (hno : ∀ t, (w.start ≤ t ∧ t ≤ w.finish) → ¬ pred t) :
    IntervalSoundFor pred (EntryExit.empty w) := by
  apply intervalSoundFor_of_correct
  intro t ht
  exact iff_of_false (hno t ht) (EntryExit.not_mem_empty w t)

theorem intervalSoundFor_singleton (w : Lookahead) (pred : ℝ → Prop) (x : ℝ)
    (hx : w.start ≤ x ∧ x ≤ w.finish) (hp : pred x)
    (honly : ∀ t, (w.start ≤ t ∧ t ≤ w.finish) → pred t → t = x) :
    IntervalSoundFor pred (EntryExit.singleton w x hx) := by
  apply intervalSoundFor_of_correct
  intro t ht
  change pred t ↔ x ≤ t ∧ t ≤ x
  constructor
  · intro h
    rw [honly t ht h]
    exact ⟨le_rfl, le_rfl⟩
  · rintro ⟨h₁, h₂⟩
    have he : t = x := by linarith
    exact he.symm ▸ hp

/-- Composition soundness needs only the source's weaker horizontal soundness
assumption; it does not assume horizontal interval correctness. -/
theorem assembleWCVInterval_sound (p : HorizontalThresholds) (f : TimeVariable)
    (hi : HorizontalInterval) (hs : horizontalIntervalSound p f hi) (w : Lookahead)
    (s v : Vec2) (ve : EntryExit w) :
    IntervalSoundFor (fun t => horizontalWCV p f (s + t • v) v ∧ ve.Mem t)
      (assembleWCVInterval p f hi w s v ve) := by
  classical
  by_cases hr : ve.exit < ve.entry
  · have ho : assembleWCVInterval p f hi w s v ve = EntryExit.empty w := by
      simp [assembleWCVInterval, hr]
    rw [ho]
    apply intervalSoundFor_empty
    rintro t _ht ⟨_, h₁, h₂⟩
    linarith
  · by_cases he : ve.entry = ve.exit
    · by_cases hh : horizontalWCV p f (s + ve.entry • v) v
      · have hone : ve.entry = ve.exit ∧ horizontalWCV p f (s + ve.entry • v) v := ⟨he, hh⟩
        have ho : assembleWCVInterval p f hi w s v ve =
            EntryExit.singleton w ve.entry ve.entry_bounds := by
          simp only [assembleWCVInterval, dite_eq_right hr, dite_eq_left hone]
        rw [ho]
        apply intervalSoundFor_singleton
        · exact ⟨hh, le_rfl, he.le⟩
        · rintro t _ht ⟨_, h₁, h₂⟩
          linarith
      · have hn : ¬ (ve.entry = ve.exit ∧ horizontalWCV p f (s + ve.entry • v) v) :=
          fun h => hh h.2
        have ho : assembleWCVInterval p f hi w s v ve = EntryExit.empty w := by
          simp only [assembleWCVInterval, dite_eq_right hr, dite_eq_right hn, dite_eq_left he]
        rw [ho]
        apply intervalSoundFor_empty
        rintro t _ht ⟨hw, h₁, h₂⟩
        have ht : t = ve.entry := by linarith
        exact hh (ht ▸ hw)
    · have hn : ¬ (ve.entry = ve.exit ∧ horizontalWCV p f (s + ve.entry • v) v) :=
        fun h => he h.1
      let hd : ve.entry < ve.exit := lt_of_le_of_ne (le_of_not_gt hr) he
      let duration := ve.positiveDuration hd
      let ni := hi duration (s + ve.entry • v) v
      have ho : assembleWCVInterval p f hi w s v ve = ve.shiftInside hd ni := by
        simp only [assembleWCVInterval, dite_eq_right hr, dite_eq_right hn, dite_eq_right he]
        rfl
      rw [ho]
      have hni := hs duration (s + ve.entry • v) v
      constructor
      · intro hnout t _ht
        have hnn : ni.Nonempty := by
          change ni.entry ≤ ni.exit
          change ni.entry + ve.entry ≤ ni.exit + ve.entry at hnout
          linarith
        constructor
        · intro hout hp
          have htau : 0 ≤ t - ve.entry ∧ t - ve.entry ≤ duration.val := by
            change 0 ≤ t - ve.entry ∧ t - ve.entry ≤ ve.exit - ve.entry
            constructor <;> linarith [hp.2.1, hp.2.2]
          have houtside : t - ve.entry < ni.entry ∨ ni.exit < t - ve.entry := by
            change t < ni.entry + ve.entry ∨ ni.exit + ve.entry < t at hout
            rcases hout with h | h
            · exact Or.inl (by linarith)
            · exact Or.inr (by linarith)
          apply (hni.1 hnn (t - ve.entry) htau).1 houtside
          rw [horizontal_advance_from]
          exact hp.1
        · intro hedge
          have hm : (ve.shiftInside hd ni).Mem t := by
            change ni.entry + ve.entry ≤ t ∧ t ≤ ni.exit + ve.entry
            change t = ni.entry + ve.entry ∨ t = ni.exit + ve.entry at hedge
            change ni.entry ≤ ni.exit at hnn
            rcases hedge with h | h <;> constructor <;> linarith
          have hmni := (EntryExit.shiftInside_mem ve hd ni t).mp hm
          have htau : 0 ≤ t - ve.entry ∧ t - ve.entry ≤ duration.val :=
            ni.mem_bounds (t - ve.entry) hmni
          have hedge' : t - ve.entry = ni.entry ∨ t - ve.entry = ni.exit := by
            change t = ni.entry + ve.entry ∨ t = ni.exit + ve.entry at hedge
            rcases hedge with h | h
            · exact Or.inl (by linarith)
            · exact Or.inr (by linarith)
          have hw := (hni.1 hnn (t - ve.entry) htau).2 hedge'
          rw [horizontal_advance_from] at hw
          have hupper : t - ve.entry ≤ ve.exit - ve.entry := htau.2
          exact ⟨hw, by constructor <;> linarith [htau.1, hupper]⟩
      · rintro ⟨t, _ht, hw, hv⟩
        have htau : 0 ≤ t - ve.entry ∧ t - ve.entry ≤ duration.val := by
          change 0 ≤ t - ve.entry ∧ t - ve.entry ≤ ve.exit - ve.entry
          constructor <;> linarith [hv.1, hv.2]
        have hshift : horizontalWCV p f ((s + ve.entry • v) + (t - ve.entry) • v) v := by
          rw [horizontal_advance_from]
          exact hw
        have hnn : ni.Nonempty := hni.2 ⟨t - ve.entry, htau, hshift⟩
        change ni.entry + ve.entry ≤ ni.exit + ve.entry
        change ni.entry ≤ ni.exit at hnn
        linarith

/-- Port of PVS `WCV_interval_sound`, retaining its soundness-only hypothesis. -/
theorem WCV_interval_sound (p : WellClearThresholds) (f : TimeVariable)
    (hi : HorizontalInterval) (hs : horizontalIntervalSound p.horizontal f hi)
    (w : Lookahead) (s v : Vec3) :
    IntervalSoundFor (fun t => WCV p f (s + t • v) v) (WCVInterval p f hi w s v) := by
  have ha := assembleWCVInterval_sound p.horizontal f hi hs w s.1 v.1
    (verticalInterval p.vertical w s.2 v.2)
  constructor
  · intro hn t ht
    have h := ha.1 hn t ht
    have hv := WCV_at_vertical_interval p f w s v t ht
    exact ⟨fun hout hw => h.1 hout (hv.mp hw), fun hedge => hv.mpr (h.2 hedge)⟩
  · rintro ⟨t, ht, hw⟩
    exact ha.2 ⟨t, ht, (WCV_at_vertical_interval p f w s v t ht).mp hw⟩

def Lookahead.horizon (w : Lookahead) : PositiveHorizon :=
  ⟨w.finish, lt_of_le_of_lt w.start_nonneg w.valid⟩

/-- PVS `WCV_detection`, retaining equal and reversed lookahead endpoints. -/
noncomputable def WCVDetection (p : WellClearThresholds) (f : TimeVariable)
    (hi : HorizontalInterval) (B : ℝ) (hB : 0 ≤ B) (T : PositiveHorizon)
    (s v : Vec3) : Prop := by
  classical
  exact if he : B = T.val then WCV p f (s + B • v) v
    else if hr : T.val < B then False
    else
      let w : Lookahead := ⟨B, T.val, hB, lt_of_le_of_ne (le_of_not_gt hr) he⟩
      (WCVInterval p f hi w s v).Nonempty

/-- Port of PVS `WCV_detection_correct` on the source domain `0 ≤ B < T`. -/
theorem WCV_detection_correct (p : WellClearThresholds) (f : TimeVariable)
    (hi : HorizontalInterval) (hc : horizontalIntervalCorrect p.horizontal f hi)
    (w : Lookahead) (s v : Vec3) :
    WCVDetection p f hi w.start w.start_nonneg w.horizon s v ↔
      ∃ t : ℝ, (w.start ≤ t ∧ t ≤ w.finish) ∧ WCV p f (s + t • v) v := by
  classical
  have he : ¬ w.start = w.horizon.val := ne_of_lt w.valid
  have hr : ¬ w.horizon.val < w.start := not_lt.mpr w.valid.le
  unfold WCVDetection
  rw [dite_eq_right he, dite_eq_right hr]
  change (WCVInterval p f hi w s v).Nonempty ↔ _
  rw [EntryExit.nonempty_def]
  constructor
  · rintro ⟨t, h₀, hT, hm⟩
    exact ⟨t, ⟨h₀, hT⟩, (WCV_interval_correct p f hi hc w s v t ⟨h₀, hT⟩).mpr hm⟩
  · rintro ⟨t, ht, hw⟩
    exact ⟨t, ht.1, ht.2, (WCV_interval_correct p f hi hc w s v t ht).mp hw⟩

/-- The same detector is exact for singleton and reversed windows as well.
This extends the source theorem's domain and is not counted as another PVS port. -/
theorem WCV_detection_all_windows_correct (p : WellClearThresholds) (f : TimeVariable)
    (hi : HorizontalInterval) (hc : horizontalIntervalCorrect p.horizontal f hi)
    (B : ℝ) (hB : 0 ≤ B) (T : PositiveHorizon) (s v : Vec3) :
    WCVDetection p f hi B hB T s v ↔
      ∃ t : ℝ, (B ≤ t ∧ t ≤ T.val) ∧ WCV p f (s + t • v) v := by
  classical
  by_cases he : B = T.val
  · unfold WCVDetection
    rw [dite_eq_left he]
    constructor
    · intro hw
      exact ⟨B, ⟨le_rfl, he.le⟩, hw⟩
    · rintro ⟨t, ht, hw⟩
      have htB : t = B := by linarith [ht.1, ht.2]
      exact htB ▸ hw
  · by_cases hr : T.val < B
    · unfold WCVDetection
      rw [dite_eq_right he, dite_eq_left hr]
      constructor
      · exact False.elim
      · rintro ⟨t, ht, _⟩
        linarith [ht.1, ht.2]
    · let w : Lookahead := ⟨B, T.val, hB, lt_of_le_of_ne (le_of_not_gt hr) he⟩
      exact WCV_detection_correct p f hi hc w s v

/-- The literal source condition excludes a warning/nonwarning/warning pattern
at ordered times in any valid lookahead window. -/
def WCVLocallyConvex (p : WellClearThresholds) (f : TimeVariable) : Prop :=
  ∀ (w : Lookahead) (s v : Vec3), ¬ ∃ t₁ t₂ t₃ : ℝ,
    (w.start ≤ t₁ ∧ t₁ ≤ w.finish) ∧
    (w.start ≤ t₂ ∧ t₂ ≤ w.finish) ∧
    (w.start ≤ t₃ ∧ t₃ ≤ w.finish) ∧
    t₁ ≤ t₂ ∧ t₂ ≤ t₃ ∧ WCV p f (s + t₁ • v) v ∧
    ¬ WCV p f (s + t₂ • v) v ∧ WCV p f (s + t₃ • v) v

/-- Port of PVS `WCV_locally_convex`. -/
theorem WCV_locally_convex (p : WellClearThresholds) (f : TimeVariable)
    (hex : ∃ hi : HorizontalInterval, horizontalIntervalCorrect p.horizontal f hi) :
    WCVLocallyConvex p f := by
  rcases hex with ⟨hi, hc⟩
  rintro w s v ⟨t₁, t₂, t₃, ht₁, ht₂, ht₃, h₁₂, h₂₃, hw₁, hn₂, hw₃⟩
  have hm₁ := (WCV_interval_correct p f hi hc w s v t₁ ht₁).mp hw₁
  have hm₃ := (WCV_interval_correct p f hi hc w s v t₃ ht₃).mp hw₃
  apply hn₂
  apply (WCV_interval_correct p f hi hc w s v t₂ ht₂).mpr
  exact ⟨le_trans hm₁.1 h₁₂, le_trans h₂₃ hm₃.2⟩

/-- Concrete three-dimensional TCPA warning predicate. -/
def WCVTCPA (p : WellClearThresholds) (s v : Vec3) : Prop := WCV p tcpaTimeVariable s v

noncomputable def WCVTCPAInterval (p : WellClearThresholds) (w : Lookahead)
    (s v : Vec3) : EntryExit w :=
  WCVInterval p tcpaTimeVariable (horizontalTCPAInterval p.horizontal) w s v

noncomputable def WCVTCPADetection (p : WellClearThresholds) (B : ℝ) (hB : 0 ≤ B)
    (T : PositiveHorizon) (s v : Vec3) : Prop :=
  WCVDetection p tcpaTimeVariable (horizontalTCPAInterval p.horizontal) B hB T s v

/-- Unconditional concrete TCPA instance of the generic composition theorem. -/
theorem WCV_TCPA_interval_correct (p : WellClearThresholds) (w : Lookahead)
    (s v : Vec3) (t : ℝ) (ht : w.start ≤ t ∧ t ≤ w.finish) :
    WCVTCPA p (s + t • v) v ↔ (WCVTCPAInterval p w s v).Mem t :=
  WCV_interval_correct p tcpaTimeVariable (horizontalTCPAInterval p.horizontal)
    (horizontal_WCV_tcpa_interval_correct p.horizontal) w s v t ht

theorem WCV_TCPA_detection_correct (p : WellClearThresholds) (B : ℝ) (hB : 0 ≤ B)
    (T : PositiveHorizon) (s v : Vec3) :
    WCVTCPADetection p B hB T s v ↔
      ∃ t : ℝ, (B ≤ t ∧ t ≤ T.val) ∧ WCVTCPA p (s + t • v) v :=
  WCV_detection_all_windows_correct p tcpaTimeVariable (horizontalTCPAInterval p.horizontal)
    (horizontal_WCV_tcpa_interval_correct p.horizontal) B hB T s v

theorem WCV_TCPA_interval_sound (p : WellClearThresholds) (w : Lookahead) (s v : Vec3) :
    IntervalSoundFor (fun t => WCVTCPA p (s + t • v) v) (WCVTCPAInterval p w s v) :=
  WCV_interval_sound p tcpaTimeVariable (horizontalTCPAInterval p.horizontal)
    (horizontal_WCV_tcpa_interval_sound p.horizontal) w s v

theorem WCV_TCPA_locally_convex (p : WellClearThresholds) : WCVLocallyConvex p tcpaTimeVariable :=
  WCV_locally_convex p tcpaTimeVariable
    ⟨horizontalTCPAInterval p.horizontal, horizontal_WCV_tcpa_interval_correct p.horizontal⟩

end Daidalus

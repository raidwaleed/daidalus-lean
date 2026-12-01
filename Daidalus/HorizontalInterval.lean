module

public import Daidalus.Horizontal
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# The horizontal TCPA warning interval

Real-valued translation of NASA DAIDALUS `horizontal_WCV_tcpa.pvs`.
The original branch structure is retained, including the discriminant branches.
See `SOURCE_MAP.md` for domains and correspondence.
-/

namespace Daidalus

def det (s v : Vec2) : ℝ := s.1 * v.2 - s.2 * v.1

/-- PVS `ACCoRD.horizontal.Delta`. -/
def horizontalDelta (p : HorizontalThresholds) (s v : Vec2) : ℝ :=
  p.distance ^ 2 * sqNorm v - (det s v) ^ 2

/-- PVS `Theta_D`, via `root2b`. Source uses it only for nonzero speed and
nonnegative discriminant; corresponding Lean results preserve these domains. -/
noncomputable def thetaD (p : HorizontalThresholds) (s v : Vec2) (eps : ℝ) : ℝ :=
  (-dot s v + eps * Real.sqrt (horizontalDelta p s v)) / sqNorm v

theorem horizontalDelta_equiv (p : HorizontalThresholds) (s v : Vec2) :
    horizontalDelta p s v = (dot s v) ^ 2 - sqNorm v * (sqNorm s - p.distance ^ 2) := by
  unfold horizontalDelta det sqNorm dot
  ring

theorem dot_advance (s v : Vec2) (t : ℝ) :
    dot (s + t • v) v = dot s v + t * sqNorm v := by
  change (s.1 + t * v.1) * v.1 + (s.2 + t * v.2) * v.2 =
    (s.1 * v.1 + s.2 * v.2) + t * (v.1 * v.1 + v.2 * v.2)
  ring

theorem sqNorm_advance (s v : Vec2) (t : ℝ) :
    sqNorm (s + t • v) = sqNorm s + 2 * t * dot s v + t ^ 2 * sqNorm v := by
  change (s.1 + t * v.1) * (s.1 + t * v.1) +
    (s.2 + t * v.2) * (s.2 + t * v.2) =
    (s.1 * s.1 + s.2 * s.2) + 2 * t * (s.1 * v.1 + s.2 * v.2) +
      t ^ 2 * (v.1 * v.1 + v.2 * v.2)
  ring

theorem horizontalTCA_mul (s v : Vec2) (hv : v ≠ 0) :
    horizontalTCA s v * sqNorm v = -dot s v := by
  exact div_mul_cancel₀ _ (ne_of_gt (sqNorm_pos hv))

theorem horizontalTCA_advance (s v : Vec2) (t : ℝ) (hv : v ≠ 0) :
    horizontalTCA (s + t • v) v = horizontalTCA s v - t := by
  unfold horizontalTCA
  rw [dot_advance]
  field_simp [ne_of_gt (sqNorm_pos hv)]
  ring

theorem closest_point_advance (s v : Vec2) (t : ℝ) (hv : v ≠ 0) :
    (s + t • v) + horizontalTCA (s + t • v) v • v =
      s + horizontalTCA s v • v := by
  rw [horizontalTCA_advance s v t hv]
  ext <;> simp [smul_eq_mul] <;> ring

theorem dot_advance_neg_iff (s v : Vec2) (t : ℝ) (hv : v ≠ 0) :
    dot (s + t • v) v < 0 ↔ t < horizontalTCA s v := by
  rw [dot_advance]
  have ha := sqNorm_pos hv
  have hk := horizontalTCA_mul s v hv
  constructor <;> intro h <;> nlinarith

private theorem center_value (a b c k : ℝ) (hk : k * a = -b) :
    a * (c + 2 * k * b + k ^ 2 * a) = a * c - b ^ 2 := by
  have hb : b = -k * a := by nlinarith [hk]
  rw [hb]
  ring

theorem horizontalDelta_miss (p : HorizontalThresholds) (s v : Vec2) (hv : v ≠ 0) :
    horizontalDelta p s v =
      sqNorm v * (p.distance ^ 2 - sqNorm (s + horizontalTCA s v • v)) := by
  rw [sqNorm_advance]
  have hc := center_value (sqNorm v) (dot s v) (sqNorm s) (horizontalTCA s v)
    (horizontalTCA_mul s v hv)
  rw [horizontalDelta_equiv]
  nlinarith [hc]

theorem horizontalDelta_nonneg_iff (p : HorizontalThresholds) (s v : Vec2) (hv : v ≠ 0) :
    0 ≤ horizontalDelta p s v ↔
      sqNorm (s + horizontalTCA s v • v) ≤ p.distance ^ 2 := by
  rw [horizontalDelta_miss p s v hv]
  have ha := sqNorm_pos hv
  constructor <;> intro h <;> nlinarith

private theorem square_le_iff_sqrt (q d : ℝ) :
    q ^ 2 ≤ d ↔ 0 ≤ d ∧ -Real.sqrt d ≤ q ∧ q ≤ Real.sqrt d := by
  constructor
  · intro h
    have hd : 0 ≤ d := le_trans (sq_nonneg q) h
    have hr := Real.sqrt_nonneg d
    have hr2 := Real.sq_sqrt hd
    exact ⟨hd, by nlinarith, by nlinarith⟩
  · rintro ⟨hd, hlo, hhi⟩
    have hr2 := Real.sq_sqrt hd
    have hp := mul_nonneg (by linarith : 0 ≤ q + Real.sqrt d)
      (by linarith : 0 ≤ Real.sqrt d - q)
    nlinarith

theorem horizontal_proximity_iff (p : HorizontalThresholds) (s v : Vec2)
    (t : ℝ) (hv : v ≠ 0) :
    sqNorm (s + t • v) ≤ p.distance ^ 2 ↔
      0 ≤ horizontalDelta p s v ∧ thetaD p s v (-1) ≤ t ∧ t ≤ thetaD p s v 1 := by
  have ha := sqNorm_pos hv
  have he : sqNorm v * (sqNorm (s + t • v) - p.distance ^ 2) =
      (sqNorm v * t + dot s v) ^ 2 - horizontalDelta p s v := by
    rw [sqNorm_advance, horizontalDelta_equiv]
    ring
  have hq : sqNorm (s + t • v) ≤ p.distance ^ 2 ↔
      (sqNorm v * t + dot s v) ^ 2 ≤ horizontalDelta p s v := by
    constructor <;> intro h <;> nlinarith
  rw [hq, square_le_iff_sqrt]
  simp only [thetaD, neg_one_mul, one_mul, div_le_iff₀ ha, le_div_iff₀ ha]
  constructor <;> rintro ⟨hd, hlo, hhi⟩ <;>
    exact ⟨hd, by nlinarith, by nlinarith⟩

theorem thetaD_brackets_tca (p : HorizontalThresholds) (s v : Vec2) (hv : v ≠ 0) :
    thetaD p s v (-1) ≤ horizontalTCA s v ∧
      horizontalTCA s v ≤ thetaD p s v 1 := by
  have ha := (sqNorm_pos hv).le
  have hr := Real.sqrt_nonneg (horizontalDelta p s v)
  simp only [thetaD, horizontalTCA, neg_one_mul, one_mul]
  exact ⟨div_le_div_of_nonneg_right (by linarith) ha,
    div_le_div_of_nonneg_right (by linarith) ha⟩

/-- Unbounded characterization used to verify the original bounded algorithm.
It quantifies over all real observation times, not only the future lookahead. -/
theorem horizontal_TCPA_unbounded (p : HorizontalThresholds) (s v : Vec2)
    (t : ℝ) (hv : v ≠ 0) :
    horizontalWCVTCPA p (s + t • v) v ↔
      0 ≤ horizontalDelta p s v ∧
      min (thetaD p s v (-1)) (horizontalTCA s v - p.time) ≤ t ∧
      t ≤ thetaD p s v 1 := by
  rw [horizontal_WCV_tcpa_rew, horizontal_proximity_iff p s v t hv,
    dot_advance_neg_iff s v t hv, closest_point_advance s v t hv,
    ← horizontalDelta_nonneg_iff p s v hv, horizontalTCA_advance s v t hv]
  have hk := thetaD_brackets_tca p s v hv
  constructor
  · rintro (⟨hd, hlo, hhi⟩ | ⟨hconv, hd, htime⟩)
    · exact ⟨hd, le_trans (min_le_left _ _) hlo, hhi⟩
    · exact ⟨hd, le_trans (min_le_right _ _) (by linarith), le_trans hconv.le hk.2⟩
  · rintro ⟨hd, hlo, hhi⟩
    rcases min_le_iff.mp hlo with hentry | htime
    · exact Or.inl ⟨hd, hentry, hhi⟩
    · by_cases hentry : thetaD p s v (-1) ≤ t
      · exact Or.inl ⟨hd, hentry, hhi⟩
      · exact Or.inr ⟨by linarith [hk.1], hd, by linarith⟩

/-- The final `tmin` expression in the PVS algorithm. -/
noncomputable def tcpALower (p : HorizontalThresholds) (s v : Vec2) : ℝ :=
  min (thetaD p s v (-1)) (horizontalTCA s v - p.time)

/-- Literal endpoint translation of `horizontal_WCV_tcpa_interval`. Boundedness
is proved separately and used to construct the PVS-style dependent record. -/
noncomputable def horizontalTCPARawInterval (p : HorizontalThresholds) (T : ℝ)
    (s v : Vec2) : ℝ × ℝ :=
  if sqNorm v = 0 ∧ sqNorm s ≤ p.distance ^ 2 then (0, T)
  else if sqNorm v = 0 then (T, 0)
  else if sqNorm s ≤ p.distance ^ 2 then (0, min T (thetaD p s v 1))
  else if 0 < dot s v then (T, 0)
  else if p.distance ^ 2 < sqNorm (s + horizontalTCA s v • v) then (T, 0)
  else if horizontalDelta p s v < 0 ∧ T < horizontalTCA s v - p.time then (T, 0)
  else if horizontalDelta p s v < 0 then
    (max 0 (horizontalTCA s v - p.time), min T (horizontalTCA s v))
  else if T < tcpALower p s v then (T, 0)
  else (max 0 (tcpALower p s v), min T (thetaD p s v 1))

theorem horizontalWCVTCPA_zero_velocity (p : HorizontalThresholds) (s : Vec2) :
    horizontalWCVTCPA p s 0 ↔ sqNorm s ≤ p.distance ^ 2 := by
  rw [horizontal_WCV_tcpa_rew]
  simp

theorem horizontal_no_future_diverging (p : HorizontalThresholds) (s v : Vec2)
    (t : ℝ) (ht : 0 ≤ t) (hout : ¬ sqNorm s ≤ p.distance ^ 2) (hb : 0 < dot s v) :
    ¬ horizontalWCVTCPA p (s + t • v) v := by
  rw [horizontal_WCV_tcpa_rew]
  have hgrowth := mul_nonneg (by positivity : 0 ≤ 2 * t) hb.le
  have hquad := mul_nonneg (sq_nonneg t) (sqNorm_nonneg v)
  have hdot := mul_nonneg ht (sqNorm_nonneg v)
  rintro (h | h)
  · rw [sqNorm_advance] at h
    linarith
  · rw [dot_advance] at h
    linarith [h.1]

private theorem raw_inside (p : HorizontalThresholds) (T : ℝ) (s v : Vec2)
    (hv : v ≠ 0) (hs : sqNorm s ≤ p.distance ^ 2) :
    horizontalTCPARawInterval p T s v = (0, min T (thetaD p s v 1)) := by
  have hn : sqNorm v ≠ 0 := ne_of_gt (sqNorm_pos hv)
  simp [horizontalTCPARawInterval, hn, hs]

private theorem raw_diverging (p : HorizontalThresholds) (T : ℝ) (s v : Vec2)
    (hv : v ≠ 0) (hs : ¬ sqNorm s ≤ p.distance ^ 2) (hb : 0 < dot s v) :
    horizontalTCPARawInterval p T s v = (T, 0) := by
  have hn : sqNorm v ≠ 0 := ne_of_gt (sqNorm_pos hv)
  simp [horizontalTCPARawInterval, hn, hs, hb]

private theorem raw_miss (p : HorizontalThresholds) (T : ℝ) (s v : Vec2)
    (hv : v ≠ 0) (hs : ¬ sqNorm s ≤ p.distance ^ 2) (hb : ¬ 0 < dot s v)
    (hm : p.distance ^ 2 < sqNorm (s + horizontalTCA s v • v)) :
    horizontalTCPARawInterval p T s v = (T, 0) := by
  have hn : sqNorm v ≠ 0 := ne_of_gt (sqNorm_pos hv)
  simp [horizontalTCPARawInterval, hn, hs, hb, hm]

private theorem raw_hit (p : HorizontalThresholds) (T : ℝ) (s v : Vec2)
    (hv : v ≠ 0) (hs : ¬ sqNorm s ≤ p.distance ^ 2) (hb : ¬ 0 < dot s v)
    (hm : ¬ p.distance ^ 2 < sqNorm (s + horizontalTCA s v • v)) :
    horizontalTCPARawInterval p T s v =
      if T < tcpALower p s v then (T, 0)
      else (max 0 (tcpALower p s v), min T (thetaD p s v 1)) := by
  have hn : sqNorm v ≠ 0 := ne_of_gt (sqNorm_pos hv)
  have hd := (horizontalDelta_nonneg_iff p s v hv).mpr (le_of_not_gt hm)
  simp [horizontalTCPARawInterval, hn, hs, hb, hm, not_lt.mpr hd]

/-- Exact warning membership for the literal PVS endpoint algorithm. -/
theorem horizontal_TCPA_raw_def (p : HorizontalThresholds) (T : ℝ) (hT : 0 < T)
    (s v : Vec2) (t : ℝ) (ht : 0 ≤ t ∧ t ≤ T) :
    horizontalWCVTCPA p (s + t • v) v ↔
      (horizontalTCPARawInterval p T s v).1 ≤ t ∧
      t ≤ (horizontalTCPARawInterval p T s v).2 := by
  classical
  have hempty : ¬ (T ≤ t ∧ t ≤ 0) := by rintro ⟨h₁, h₂⟩; linarith
  by_cases hv : v = 0
  · subst v
    by_cases hs : sqNorm s ≤ p.distance ^ 2
    · simp [horizontalTCPARawInterval, hs, horizontalWCVTCPA_zero_velocity, ht.1, ht.2]
    · simp [horizontalTCPARawInterval, hs, horizontalWCVTCPA_zero_velocity, hempty]
  · by_cases hs : sqNorm s ≤ p.distance ^ 2
    · rw [raw_inside p T s v hv hs, horizontal_TCPA_unbounded p s v t hv]
      have hzero := (horizontal_proximity_iff p s v 0 hv).mp (by simpa using hs)
      have hlo : min (thetaD p s v (-1)) (horizontalTCA s v - p.time) ≤ 0 :=
        le_trans (min_le_left _ _) hzero.2.1
      change (_ ∧ _ ∧ _) ↔ 0 ≤ t ∧ t ≤ min T (thetaD p s v 1)
      rw [le_min_iff]
      constructor
      · rintro ⟨_, _, hhi⟩
        exact ⟨ht.1, ht.2, hhi⟩
      · rintro ⟨_, _, hhi⟩
        exact ⟨hzero.1, le_trans hlo ht.1, hhi⟩
    · by_cases hb : 0 < dot s v
      · rw [raw_diverging p T s v hv hs hb]
        exact iff_of_false (horizontal_no_future_diverging p s v t ht.1 hs hb) hempty
      · by_cases hm : p.distance ^ 2 < sqNorm (s + horizontalTCA s v • v)
        · rw [raw_miss p T s v hv hs hb hm]
          apply iff_of_false _ hempty
          rw [horizontal_TCPA_unbounded p s v t hv]
          rintro ⟨hd, _, _⟩
          have := (horizontalDelta_nonneg_iff p s v hv).mp hd
          linarith
        · rw [raw_hit p T s v hv hs hb hm]
          rw [horizontal_TCPA_unbounded p s v t hv]
          change (_ ∧ tcpALower p s v ≤ t ∧ _) ↔ _
          have hd := (horizontalDelta_nonneg_iff p s v hv).mpr (le_of_not_gt hm)
          by_cases hlate : T < tcpALower p s v
          · rw [ite_eq_left hlate]
            apply iff_of_false _ hempty
            rintro ⟨_, hlo, _⟩
            linarith [ht.2]
          · rw [ite_eq_right hlate]
            change (_ ∧ _ ∧ _) ↔ max 0 (tcpALower p s v) ≤ t ∧ t ≤ min T (thetaD p s v 1)
            rw [max_le_iff, le_min_iff]
            constructor
            · rintro ⟨_, hlo, hhi⟩
              exact ⟨⟨ht.1, hlo⟩, ht.2, hhi⟩
            · rintro ⟨⟨_, hlo⟩, _, hhi⟩
              exact ⟨hd, hlo, hhi⟩

/-- The subtype obligations for the PVS bounded entry/exit record. -/
theorem horizontal_TCPA_raw_bounds (p : HorizontalThresholds) (T : ℝ) (hT : 0 < T)
    (s v : Vec2) :
    (0 ≤ (horizontalTCPARawInterval p T s v).1 ∧
      (horizontalTCPARawInterval p T s v).1 ≤ T) ∧
    (0 ≤ (horizontalTCPARawInterval p T s v).2 ∧
      (horizontalTCPARawInterval p T s v).2 ≤ T) := by
  classical
  by_cases hv : v = 0
  · subst v
    by_cases hs : sqNorm s ≤ p.distance ^ 2 <;>
      simp [horizontalTCPARawInterval, hs, hT.le]
  · by_cases hs : sqNorm s ≤ p.distance ^ 2
    · rw [raw_inside p T s v hv hs]
      have hzero := (horizontal_proximity_iff p s v 0 hv).mp (by simpa using hs)
      exact ⟨⟨le_rfl, hT.le⟩, ⟨le_min hT.le hzero.2.2, min_le_left _ _⟩⟩
    · by_cases hb : 0 < dot s v
      · rw [raw_diverging p T s v hv hs hb]
        exact ⟨⟨hT.le, le_rfl⟩, ⟨le_rfl, hT.le⟩⟩
      · by_cases hm : p.distance ^ 2 < sqNorm (s + horizontalTCA s v • v)
        · rw [raw_miss p T s v hv hs hb hm]
          exact ⟨⟨hT.le, le_rfl⟩, ⟨le_rfl, hT.le⟩⟩
        · rw [raw_hit p T s v hv hs hb hm]
          by_cases hlate : T < tcpALower p s v
          · rw [ite_eq_left hlate]
            exact ⟨⟨hT.le, le_rfl⟩, ⟨le_rfl, hT.le⟩⟩
          · rw [ite_eq_right hlate]
            have hk : 0 ≤ horizontalTCA s v :=
              div_nonneg (neg_nonneg.mpr (le_of_not_gt hb)) (sqNorm_nonneg v)
            have hx := le_trans hk (thetaD_brackets_tca p s v hv).2
            exact ⟨⟨le_max_left _ _, max_le hT.le (le_of_not_gt hlate)⟩,
              ⟨le_min hT.le hx, min_le_left _ _⟩⟩

abbrev PositiveHorizon := {T : ℝ // 0 < T}

def Lookahead.fromZero (T : PositiveHorizon) : Lookahead :=
  ⟨0, T.val, le_rfl, T.property⟩

/-- Typed translation of PVS `horizontal_WCV_tcpa_interval`. -/
noncomputable def horizontalTCPAInterval (p : HorizontalThresholds) (T : PositiveHorizon)
    (s v : Vec2) : EntryExit (Lookahead.fromZero T) :=
  let r := horizontalTCPARawInterval p T.val s v
  let hb := horizontal_TCPA_raw_bounds p T.val T.property s v
  ⟨r.1, r.2, hb.1, hb.2⟩

/-- Port of PVS `horizontal_WCV_tcpa_interval_def`, including both endpoints. -/
theorem horizontal_WCV_tcpa_interval_def (p : HorizontalThresholds) (T : PositiveHorizon)
    (s v : Vec2) (t : ℝ) (ht : 0 ≤ t ∧ t ≤ T.val) :
    horizontalWCVTCPA p (s + t • v) v ↔ (horizontalTCPAInterval p T s v).Mem t :=
  horizontal_TCPA_raw_def p T.val T.property s v t ht

/-- The PVS `HorizontalInterval` dependent function type. -/
abbrev HorizontalInterval :=
  (T : PositiveHorizon) → Vec2 → Vec2 → EntryExit (Lookahead.fromZero T)

def horizontalIntervalCorrect (p : HorizontalThresholds) (f : TimeVariable)
    (hi : HorizontalInterval) : Prop :=
  ∀ T s v t, (0 ≤ t ∧ t ≤ T.val) →
    (horizontalWCV p f (s + t • v) v ↔ (hi T s v).Mem t)

def horizontalIntervalSound (p : HorizontalThresholds) (f : TimeVariable)
    (hi : HorizontalInterval) : Prop :=
  ∀ T s v,
    ((hi T s v).Nonempty → ∀ t, (0 ≤ t ∧ t ≤ T.val) →
      (((t < (hi T s v).entry ∨ (hi T s v).exit < t) →
          ¬ horizontalWCV p f (s + t • v) v) ∧
        ((t = (hi T s v).entry ∨ t = (hi T s v).exit) →
          horizontalWCV p f (s + t • v) v))) ∧
    ((∃ t, (0 ≤ t ∧ t ≤ T.val) ∧ horizontalWCV p f (s + t • v) v) →
      (hi T s v).Nonempty)

/-- Port of PVS `horizontal_interval_correct_is_sound`. -/
theorem horizontal_interval_correct_is_sound (p : HorizontalThresholds) (f : TimeVariable)
    (hi : HorizontalInterval) (hc : horizontalIntervalCorrect p f hi) :
    horizontalIntervalSound p f hi := by
  intro T s v
  constructor
  · intro hn t ht
    constructor
    · intro hout hw
      have hm := (hc T s v t ht).mp hw
      rcases hout with hout | hout <;> linarith [hm.1, hm.2]
    · intro hedge
      apply (hc T s v t ht).mpr
      rcases hedge with he | he
      · rw [he]
        exact ⟨le_rfl, hn⟩
      · rw [he]
        exact ⟨hn, le_rfl⟩
  · rintro ⟨t, ht, hw⟩
    have hm := (hc T s v t ht).mp hw
    exact le_trans hm.1 hm.2

/-- Port of PVS `horizontal_WCV_tcpa_interval_correct`. -/
theorem horizontal_WCV_tcpa_interval_correct (p : HorizontalThresholds) :
    horizontalIntervalCorrect p tcpaTimeVariable (horizontalTCPAInterval p) := by
  intro T s v t ht
  exact horizontal_WCV_tcpa_interval_def p T s v t ht

/-- Port of PVS `horizontal_WCV_tcpa_interval_sound`. -/
theorem horizontal_WCV_tcpa_interval_sound (p : HorizontalThresholds) :
    horizontalIntervalSound p tcpaTimeVariable (horizontalTCPAInterval p) :=
  horizontal_interval_correct_is_sound p tcpaTimeVariable (horizontalTCPAInterval p)
    (horizontal_WCV_tcpa_interval_correct p)

/-- The earlier PVS `tcpa0` interval algorithm at `DMOD = HMD = DTHR`.
Its two contradictory miss-distance branches are retained literally. -/
noncomputable def horizontalTCPA0RawInterval (p : HorizontalThresholds) (T : ℝ)
    (s v : Vec2) : ℝ × ℝ :=
  if sqNorm v = 0 ∧ sqNorm s ≤ p.distance ^ 2 then (0, T)
  else if sqNorm v = 0 then (T, 0)
  else if sqNorm s ≤ p.distance ^ 2 then (0, min T (thetaD p s v 1))
  else if 0 < dot s v then (T, 0)
  else if p.distance ^ 2 < sqNorm (s + horizontalTCA s v • v) ∧
      sqNorm (s + horizontalTCA s v • v) ≤ p.distance ^ 2 ∧ thetaD p s v (-1) ≤ T then
    (min T (max 0 (thetaD p s v (-1))), min T (thetaD p s v 1))
  else if p.distance ^ 2 < sqNorm (s + horizontalTCA s v • v) ∧
      sqNorm (s + horizontalTCA s v • v) ≤ p.distance ^ 2 then (T, 0)
  else if p.distance ^ 2 < sqNorm (s + horizontalTCA s v • v) then (T, 0)
  else if horizontalDelta p s v < 0 ∧ T < horizontalTCA s v - p.time then (T, 0)
  else if horizontalDelta p s v < 0 then
    (max 0 (horizontalTCA s v - p.time), min T (horizontalTCA s v))
  else if T < tcpALower p s v then (T, 0)
  else (max 0 (tcpALower p s v), min T (thetaD p s v 1))

theorem horizontal_TCPA_raw_eq (p : HorizontalThresholds) (T : ℝ) (s v : Vec2) :
    horizontalTCPARawInterval p T s v = horizontalTCPA0RawInterval p T s v := by
  have h₂ : ¬ (p.distance ^ 2 < sqNorm (s + horizontalTCA s v • v) ∧
      sqNorm (s + horizontalTCA s v • v) ≤ p.distance ^ 2) := by
    rintro ⟨h₁, h₂⟩
    linarith
  have h₃ : ¬ (p.distance ^ 2 < sqNorm (s + horizontalTCA s v • v) ∧
      sqNorm (s + horizontalTCA s v • v) ≤ p.distance ^ 2 ∧ thetaD p s v (-1) ≤ T) := by
    rintro ⟨h₁, h₂, _⟩
    linarith
  simp only [horizontalTCPARawInterval, horizontalTCPA0RawInterval, h₂, h₃, ite_false]

noncomputable def horizontalTCPA0Interval (p : HorizontalThresholds) (T : PositiveHorizon)
    (s v : Vec2) : EntryExit (Lookahead.fromZero T) :=
  let r := horizontalTCPA0RawInterval p T.val s v
  let hb : (0 ≤ r.1 ∧ r.1 ≤ T.val) ∧ (0 ≤ r.2 ∧ r.2 ≤ T.val) := by
    change (0 ≤ (horizontalTCPA0RawInterval p T.val s v).1 ∧
      (horizontalTCPA0RawInterval p T.val s v).1 ≤ T.val) ∧
      (0 ≤ (horizontalTCPA0RawInterval p T.val s v).2 ∧
        (horizontalTCPA0RawInterval p T.val s v).2 ≤ T.val)
    rw [← horizontal_TCPA_raw_eq]
    exact horizontal_TCPA_raw_bounds p T.val T.property s v
  ⟨r.1, r.2, hb.1, hb.2⟩

/-- Port of PVS `horizontal_WCV_tcpa_interval_eq` for its imported equal thresholds. -/
theorem horizontal_WCV_tcpa_interval_eq (p : HorizontalThresholds) (T : PositiveHorizon)
    (s v : Vec2) : horizontalTCPAInterval p T s v = horizontalTCPA0Interval p T s v := by
  have he := congrArg Prod.fst (horizontal_TCPA_raw_eq p T.val s v)
  have hx := congrArg Prod.snd (horizontal_TCPA_raw_eq p T.val s v)
  have hrecord : ∀ (a b : EntryExit (Lookahead.fromZero T)),
      a.entry = b.entry → a.exit = b.exit → a = b := by
    rintro ⟨a, b, _, _⟩ ⟨c, d, _, _⟩ he hx
    dsimp at he hx
    subst c
    subst d
    rfl
  exact hrecord _ _ he hx

/-- A computed horizontal interval is nonempty exactly when a warning occurs
at some time in the lookahead. This is a derived corollary, not a new source-lemma count. -/
theorem horizontal_detection_correct (p : HorizontalThresholds) (T : PositiveHorizon)
    (s v : Vec2) :
    (horizontalTCPAInterval p T s v).Nonempty ↔
      ∃ t : ℝ, (0 ≤ t ∧ t ≤ T.val) ∧ horizontalWCVTCPA p (s + t • v) v := by
  rw [EntryExit.nonempty_def]
  change (∃ t, 0 ≤ t ∧ t ≤ T.val ∧ (horizontalTCPAInterval p T s v).Mem t) ↔ _
  constructor
  · rintro ⟨t, h₀, hT, hm⟩
    exact ⟨t, ⟨h₀, hT⟩, (horizontal_WCV_tcpa_interval_def p T s v t ⟨h₀, hT⟩).mpr hm⟩
  · rintro ⟨t, ht, hw⟩
    exact ⟨t, ht.1, ht.2, (horizontal_WCV_tcpa_interval_def p T s v t ht).mp hw⟩

end Daidalus

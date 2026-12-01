module

public import Daidalus.Interval
public import Mathlib.Algebra.Module.Prod
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Horizontal time variables and the TCPA warning predicate

Independent translations of selected declarations from NASA DAIDALUS
`timevars.pvs`, `horizontal_WCV.pvs`, and `horizontal_WCV_tcpa.pvs`.
`Vec2` uses a pair of exact real coordinates. See `SOURCE_MAP.md` and `NOTICE.md`.
-/

namespace Daidalus

abbrev Vec2 := ℝ × ℝ

def dot (s v : Vec2) : ℝ := s.1 * v.1 + s.2 * v.2

def sqNorm (s : Vec2) : ℝ := dot s s

@[simp] theorem dot_neg_neg (s v : Vec2) : dot (-s) (-v) = dot s v := by
  simp [dot]

@[simp] theorem sqNorm_neg (s : Vec2) : sqNorm (-s) = sqNorm s := dot_neg_neg s s

@[simp] theorem dot_zero_right (s : Vec2) : dot s 0 = 0 := by simp [dot]

@[simp] theorem sqNorm_zero : sqNorm (0 : Vec2) = 0 := by simp [sqNorm]

theorem sqNorm_nonneg (s : Vec2) : 0 ≤ sqNorm s := by
  unfold sqNorm dot
  nlinarith [sq_nonneg s.1, sq_nonneg s.2]

theorem sqNorm_eq_zero (s : Vec2) : sqNorm s = 0 ↔ s = 0 := by
  constructor
  · intro h
    have h₁ : s.1 = 0 := by
      unfold sqNorm dot at h
      nlinarith [sq_nonneg s.1, sq_nonneg s.2]
    have h₂ : s.2 = 0 := by
      unfold sqNorm dot at h
      nlinarith [sq_nonneg s.1, sq_nonneg s.2]
    exact Prod.ext h₁ h₂
  · rintro rfl
    exact sqNorm_zero

theorem sqNorm_pos {v : Vec2} (hv : v ≠ 0) : 0 < sqNorm v :=
  lt_of_le_of_ne (sqNorm_nonneg v) (Ne.symm (mt (sqNorm_eq_zero v).mp hv))

theorem velocity_ne_zero_of_dot_ne_zero {s v : Vec2} (h : dot s v ≠ 0) : v ≠ 0 := by
  rintro rfl
  exact h (dot_zero_right s)

/-- PVS `horizontal_tca`, used only on nonzero velocity in source theorems. -/
noncomputable def horizontalTCA (s v : Vec2) : ℝ := -(dot s v) / sqNorm v

/-- PVS `timevars.tcpa`: the time of closest approach, with zero for zero speed. -/
noncomputable def tcpa (s v : Vec2) : ℝ := if v = 0 then 0 else horizontalTCA s v

theorem tcpa_eq_horizontalTCA (s v : Vec2) : tcpa s v = horizontalTCA s v := by
  classical
  by_cases hv : v = 0
  · simp [tcpa, horizontalTCA, hv]
  · exact ite_eq_right hv

@[simp] theorem horizontalTCA_symm (s v : Vec2) :
    horizontalTCA (-s) (-v) = horizontalTCA s v := by
  simp [horizontalTCA]

/-- Port of PVS `timevars.tcpa_symm`. -/
theorem tcpa_symm (s v : Vec2) : tcpa s v = tcpa (-s) (-v) := by
  simp only [tcpa_eq_horizontalTCA, horizontalTCA_symm]

theorem tcpa_zero_of_dot_zero {s v : Vec2} (h : dot s v = 0) : tcpa s v = 0 := by
  simp [tcpa_eq_horizontalTCA, horizontalTCA, h]

theorem tcpa_pos_of_converging {s v : Vec2} (h : dot s v < 0) : 0 < tcpa s v := by
  rw [tcpa_eq_horizontalTCA, horizontalTCA]
  exact div_pos (neg_pos.mpr h)
    (sqNorm_pos (velocity_ne_zero_of_dot_ne_zero (ne_of_lt h)))

/-- PVS `TimeVar` is a subtype constrained by its behavior on diverging states. -/
structure TimeVariable where
  toFun : Vec2 → Vec2 → ℝ
  diverging : ∀ s v, 0 < dot s v → toFun s v < 0

instance : CoeFun TimeVariable (fun _ => Vec2 → Vec2 → ℝ) := ⟨TimeVariable.toFun⟩

def TimeVariable.Symmetric (f : TimeVariable) : Prop := ∀ s v, f s v = f (-s) (-v)

/-- Port of the PVS `tcpa_timevar` subtype judgement. -/
theorem tcpa_timevar (s v : Vec2) (h : 0 < dot s v) : tcpa s v < 0 := by
  rw [tcpa_eq_horizontalTCA, horizontalTCA]
  exact div_neg_of_neg_of_pos (neg_neg_of_pos h)
    (sqNorm_pos (velocity_ne_zero_of_dot_ne_zero (ne_of_gt h)))

noncomputable def tcpaTimeVariable : TimeVariable := ⟨tcpa, tcpa_timevar⟩

/-- Port of PVS `max_tvar`, including its `max_tvar_timevar` subtype obligation. -/
noncomputable def maxTimeVariable (f : TimeVariable) : TimeVariable where
  toFun s v := max (f s v) (f (-s) (-v))
  diverging s v h := max_lt (f.diverging s v h)
    (f.diverging (-s) (-v) (by simpa using h))

/-- Port of PVS `max_tvar_symm`. -/
theorem max_tvar_symm (f : TimeVariable) : (maxTimeVariable f).Symmetric := by
  intro s v
  simp only [maxTimeVariable, neg_neg]
  exact max_comm _ _

/-- Port of PVS `min_tvar`, including its `min_tvar_timevar` subtype obligation. -/
noncomputable def minTimeVariable (f : TimeVariable) : TimeVariable where
  toFun s v := min (f s v) (f (-s) (-v))
  diverging s v h := lt_of_le_of_lt (min_le_left _ _) (f.diverging s v h)

/-- Port of PVS `min_tvar_symm`. -/
theorem min_tvar_symm (f : TimeVariable) : (minTimeVariable f).Symmetric := by
  intro s v
  simp only [minTimeVariable, neg_neg]
  exact min_comm _ _

/-- PVS `tau` is defined only when the relative-position/velocity dot product is nonzero. -/
noncomputable def tau (s v : Vec2) : ℝ := -sqNorm s / dot s v

theorem dot_sq_le_sqNorm_mul (s v : Vec2) : (dot s v) ^ 2 ≤ sqNorm s * sqNorm v := by
  unfold sqNorm dot
  nlinarith [sq_nonneg (s.1 * v.2 - s.2 * v.1)]

/-- Port of PVS `tau_tca`, retaining its strict-convergence hypothesis. -/
theorem tau_tca (s v : Vec2) (h : dot s v < 0) : horizontalTCA s v ≤ tau s v := by
  have hv := sqNorm_pos (velocity_ne_zero_of_dot_ne_zero (ne_of_lt h))
  unfold tau horizontalTCA
  apply (le_div_iff_of_neg h).mpr
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hv).mpr
  nlinarith [dot_sq_le_sqNorm_mul s v]

/-- PVS `TTHR : nnreal` and `DTHR : posreal`. -/
structure HorizontalThresholds where
  time : ℝ
  distance : ℝ
  time_nonneg : 0 ≤ time
  distance_pos : 0 < distance

/-- PVS `horizontal_WCV`. A true predicate means a horizontal well-clear violation. -/
def horizontalWCV (p : HorizontalThresholds) (f : TimeVariable) (s v : Vec2) : Prop :=
  sqNorm s ≤ p.distance ^ 2 ∨
    (sqNorm (s + tcpa s v • v) ≤ p.distance ^ 2 ∧ 0 ≤ f s v ∧ f s v ≤ p.time)

/-- Port of PVS `horizontal_WCV_symm`. -/
theorem horizontal_WCV_symm (p : HorizontalThresholds) (f : TimeVariable)
    (hf : f.Symmetric) (s v : Vec2) :
    horizontalWCV p f s v ↔ horizontalWCV p f (-s) (-v) := by
  have hp : -s + tcpa (-s) (-v) • (-v) = -(s + tcpa s v • v) := by
    rw [← tcpa_symm s v]
    simp [add_comm]
  simp only [horizontalWCV, hp, sqNorm_neg, ← hf s v]

def preLe (p : HorizontalThresholds) (s v : Vec2) : Prop :=
  dot s v < 0 ∧ p.distance ^ 2 < sqNorm s ∧
    sqNorm (s + tcpa s v • v) ≤ p.distance ^ 2

def preTimeVariable (p : HorizontalThresholds) (f : TimeVariable) : Prop :=
  ∀ s v, preLe p s v → 0 < f s v

def timeVariableLE (p : HorizontalThresholds) (f g : TimeVariable) : Prop :=
  ∀ s v, preLe p s v → f s v ≤ g s v

theorem horizontalWCV_converging (p : HorizontalThresholds) (f : TimeVariable)
    (s v : Vec2) (hout : ¬ sqNorm s ≤ p.distance ^ 2)
    (hw : horizontalWCV p f s v) : dot s v < 0 := by
  rcases hw with h | ⟨hmiss, htime, _⟩
  · exact False.elim (hout h)
  · by_contra hc
    rcases lt_or_eq_of_le (le_of_not_gt hc) with hpos | hzero
    · have := f.diverging s v hpos
      linarith
    · have ht : tcpa s v = 0 := tcpa_zero_of_dot_zero hzero.symm
      simp only [ht, zero_smul, add_zero] at hmiss
      exact hout hmiss

/-- Port of PVS `horizontal_WCV_incl`. -/
theorem horizontal_WCV_incl (p : HorizontalThresholds) (f g : TimeVariable)
    (hf : preTimeVariable p f) (_hg : preTimeVariable p g)
    (hfg : timeVariableLE p f g) (s v : Vec2) (hw : horizontalWCV p g s v) :
    horizontalWCV p f s v := by
  by_cases hins : sqNorm s ≤ p.distance ^ 2
  · exact Or.inl hins
  · have hc := horizontalWCV_converging p g s v hins hw
    rcases hw with h | ⟨hmiss, _, htime⟩
    · exact False.elim (hins h)
    · have hp : preLe p s v := ⟨hc, lt_of_not_ge hins, hmiss⟩
      exact Or.inr ⟨hmiss, (hf s v hp).le, le_trans (hfg s v hp) htime⟩

def horizontalWCVTCPA (p : HorizontalThresholds) (s v : Vec2) : Prop :=
  horizontalWCV p tcpaTimeVariable s v

/-- Port of the `horizontal_WCV_tcpa.tcpa_timevar` pre-time-variable judgement. -/
theorem tcpa_pre_timevar (p : HorizontalThresholds) : preTimeVariable p tcpaTimeVariable := by
  intro s v hp
  exact tcpa_pos_of_converging hp.1

/-- Port of PVS `horizontal_WCV_tcpa_symm`. -/
theorem horizontal_WCV_tcpa_symm (p : HorizontalThresholds) (s v : Vec2) :
    horizontalWCVTCPA p s v ↔ horizontalWCVTCPA p (-s) (-v) :=
  horizontal_WCV_symm p tcpaTimeVariable tcpa_symm s v

/-- Port of PVS `horizontal_WCV_tcpa_rew`. -/
theorem horizontal_WCV_tcpa_rew (p : HorizontalThresholds) (s v : Vec2) :
    horizontalWCVTCPA p s v ↔
      (sqNorm s ≤ p.distance ^ 2 ∨
        (dot s v < 0 ∧ sqNorm (s + horizontalTCA s v • v) ≤ p.distance ^ 2 ∧
          horizontalTCA s v ≤ p.time)) := by
  constructor
  · intro hw
    by_cases hins : sqNorm s ≤ p.distance ^ 2
    · exact Or.inl hins
    · have hc := horizontalWCV_converging p tcpaTimeVariable s v hins hw
      rcases hw with h | ⟨hmiss, _, htime⟩
      · exact False.elim (hins h)
      · exact Or.inr ⟨hc, by simpa only [tcpa_eq_horizontalTCA] using hmiss,
          by simpa only [tcpaTimeVariable, tcpa_eq_horizontalTCA] using htime⟩
  · rintro (h | ⟨hc, hmiss, htime⟩)
    · exact Or.inl h
    · exact Or.inr ⟨by simpa only [tcpa_eq_horizontalTCA] using hmiss,
        (tcpa_pos_of_converging hc).le,
        by simpa only [tcpaTimeVariable, tcpa_eq_horizontalTCA] using htime⟩

/-- PVS `horizontal_WCV_tcpa0` specialized to `DMOD = HMD = DTHR`, as imported
by `horizontal_WCV_tcpa.pvs`. The general unequal-threshold detector is not ported. -/
def horizontalWCVTCPA0 (p : HorizontalThresholds) (s v : Vec2) : Prop :=
  sqNorm s ≤ p.distance ^ 2 ∨
    (sqNorm v ≠ 0 ∧ sqNorm (s + horizontalTCA s v • v) ≤ p.distance ^ 2 ∧
      dot s v ≤ 0 ∧ horizontalTCA s v ≤ p.time)

/-- Port of PVS `horizontal_WCV_tcpa_eq`, with the imported equal thresholds. -/
theorem horizontal_WCV_tcpa_eq (p : HorizontalThresholds) (s v : Vec2) :
    horizontalWCVTCPA p s v ↔ horizontalWCVTCPA0 p s v := by
  rw [horizontal_WCV_tcpa_rew]
  unfold horizontalWCVTCPA0
  constructor
  · rintro (h | ⟨hc, hmiss, htime⟩)
    · exact Or.inl h
    · exact Or.inr ⟨ne_of_gt (sqNorm_pos (velocity_ne_zero_of_dot_ne_zero (ne_of_lt hc))),
        hmiss, hc.le, htime⟩
  · rintro (h | ⟨_, hmiss, hdot, htime⟩)
    · exact Or.inl h
    · by_cases hins : sqNorm s ≤ p.distance ^ 2
      · exact Or.inl hins
      · have hn : dot s v ≠ 0 := by
          intro hz
          have ht : horizontalTCA s v = 0 := by simp [horizontalTCA, hz]
          simp only [ht, zero_smul, add_zero] at hmiss
          exact hins hmiss
        exact Or.inr ⟨lt_of_le_of_ne hdot hn, hmiss, htime⟩

end Daidalus

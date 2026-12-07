module

public import Daidalus.ComputableStrict
public import Daidalus.ComputableTaumod
public import Daidalus.AlertingStrict

@[expose] public section

/-!
# Exact refinement: computable strict alertor `Rat` ↔ real-valued `threshAlertStrict`

Links `Daidalus.ComputableStrict` (`threshAlertStrictQ`, `alertLevelStrictQ`) to the real
specification `threshAlertStrict` / `alertLevelStrict` of `Daidalus.AlertingStrict` by exact
bidirectional equivalence. The only analytic step is the sqrt-elimination for the endpoints of
the horizontal `taumod` warning interval `[r₋, θ₊]`.
-/

namespace Daidalus

-- =========================================================================
-- Real-side sqrt elimination
-- =========================================================================

theorem lt_sqrt_iff' {x D : ℝ} : x < Real.sqrt D ↔ x < 0 ∨ x ^ 2 < D := by
  constructor
  · intro h
    by_cases hx : x < 0
    · exact Or.inl hx
    · exact Or.inr ((Real.lt_sqrt (not_lt.mp hx)).mp h)
  · rintro (h | h)
    · exact lt_of_lt_of_le h (Real.sqrt_nonneg D)
    · exact lt_of_le_of_lt (le_abs_self x)
        ((Real.lt_sqrt (abs_nonneg x)).mpr (by rwa [sq_abs]))

/-- `e < θ₊` without square roots. -/
theorem lt_thetaD_pos_iff (p : HorizontalThresholds) (s v : Vec2) (hv : v ≠ 0) (e : ℝ) :
    e < thetaD p s v 1 ↔
      sqNorm v * e + dot s v < 0 ∨ (sqNorm v * e + dot s v) ^ 2 < horizontalDelta p s v := by
  have ha : 0 < sqNorm v := sqNorm_pos hv
  unfold thetaD
  rw [lt_div_iff₀ ha, ← lt_sqrt_iff']
  constructor <;> intro h <;> linarith

/-- Strict twin of `quadRoot_neg_le_iff`. -/
theorem quadRoot_neg_lt_iff {a b c H : ℝ} (ha : 0 < a) :
    quadRoot a b c (-1) < H ↔ 0 < 2 * a * H + b ∨ a * H ^ 2 + b * H + c < 0 := by
  have ha2 : 0 < 2 * a := by linarith
  have hident : (2 * a * H + b) ^ 2 - discr a b c = 4 * a * (a * H ^ 2 + b * H + c) := by
    unfold discr
    ring
  unfold quadRoot
  rw [div_lt_iff₀ ha2]
  have h1 : -b + -1 * Real.sqrt (discr a b c) < H * (2 * a) ↔
      -(2 * a * H + b) < Real.sqrt (discr a b c) := by
    constructor <;> intro h <;> linarith
  rw [h1, lt_sqrt_iff']
  have h2 : 2 * a * H + b > 0 ↔ -(2 * a * H + b) < 0 := by
    constructor <;> intro h <;> linarith
  have h3 : (-(2 * a * H + b)) ^ 2 < discr a b c ↔ a * H ^ 2 + b * H + c < 0 := by
    rw [neg_sq]
    constructor
    · intro h
      by_contra hn
      have : 0 ≤ a * H ^ 2 + b * H + c := not_lt.mp hn
      nlinarith
    · intro h
      nlinarith
  rw [← h2, h3]

/-- The lower root of the `taumod` quadratic lies strictly below `θ₊` iff `TTHR > 0` or
`Δ > 0` (given `Δ ≥ 0`). -/
theorem quadRoot_neg_lt_thetaD_iff (p : HorizontalThresholds) (s v : Vec2) (hv : v ≠ 0)
    (hd : 0 ≤ horizontalDelta p s v) :
    quadRoot (taumodA v) (taumodB p s v) (taumodC p s v) (-1) < thetaD p s v 1 ↔
      0 < p.time ∨ 0 < horizontalDelta p s v := by
  have ha : 0 < sqNorm v := sqNorm_pos hv
  have hdisc := taumod_discr_eq p s v
  have hs1 := Real.sqrt_nonneg (discr (taumodA v) (taumodB p s v) (taumodC p s v))
  have hs2 := Real.sqrt_nonneg (horizontalDelta p s v)
  unfold quadRoot thetaD
  rw [div_lt_div_iff₀ (by unfold taumodA; linarith) ha]
  simp only [taumodA, taumodB] at hs1 hdisc ⊢
  constructor
  · intro h
    by_contra hn
    rw [not_or, not_lt, not_lt] at hn
    have ht : p.time = 0 := le_antisymm hn.1 p.time_nonneg
    have hD : horizontalDelta p s v = 0 := le_antisymm hn.2 hd
    have hdd : discr (sqNorm v) (2 * dot s v + p.time * sqNorm v) (taumodC p s v) = 0 := by
      rw [hdisc, ht, hD]; ring
    rw [hdd, hD, ht] at h
    simp at h
    nlinarith
  · rintro (h | h)
    · have h1 : 0 < p.time * sqNorm v * sqNorm v := by positivity
      nlinarith [mul_nonneg ha.le hs1, mul_nonneg ha.le hs2]
    · have h2 : 0 < Real.sqrt (horizontalDelta p s v) := Real.sqrt_pos.mpr h
      have h1 : 0 ≤ p.time * sqNorm v * sqNorm v := by
        have := p.time_nonneg
        positivity
      nlinarith [mul_nonneg ha.le hs1, mul_pos ha h2]

/-- Two distinct warning times of the horizontal `taumod` detector inside `[e₁, e₂]`
(nonzero relative velocity). -/
theorem horizontal_taumod_pair_iff (p : HorizontalThresholds) (e₁ e₂ : ℝ) (s v : Vec2)
    (hv : v ≠ 0) :
    (∃ t₁ t₂ : ℝ, e₁ ≤ t₁ ∧ t₁ < t₂ ∧ t₂ ≤ e₂ ∧
        horizontalWCVTaumod p (s + t₁ • v) v ∧ horizontalWCVTaumod p (s + t₂ • v) v) ↔
      e₁ < e₂ ∧ 0 ≤ horizontalDelta p s v ∧ e₁ < thetaD p s v 1 ∧
        quadRoot (taumodA v) (taumodB p s v) (taumodC p s v) (-1) < e₂ ∧
        quadRoot (taumodA v) (taumodB p s v) (taumodC p s v) (-1) < thetaD p s v 1 := by
  simp only [horizontal_taumod_unbounded p s v _ hv]
  constructor
  · rintro ⟨t₁, t₂, h₁, h₁₂, h₂, ⟨hd, hr₁, ht₁⟩, ⟨_, hr₂, ht₂⟩⟩
    exact ⟨by linarith, hd, by linarith, by linarith, by linarith⟩
  · rintro ⟨h12, hd, h1θ, hre, hrθ⟩
    have hlt : max e₁ (quadRoot (taumodA v) (taumodB p s v) (taumodC p s v) (-1)) <
        min e₂ (thetaD p s v 1) := by
      rw [max_lt_iff, lt_min_iff, lt_min_iff]
      exact ⟨⟨h12, h1θ⟩, hre, hrθ⟩
    refine ⟨max e₁ _, min e₂ _, le_max_left _ _, hlt, min_le_left _ _,
      ⟨hd, le_max_right _ _, le_trans hlt.le (min_le_right _ _)⟩,
      ⟨hd, le_trans (le_max_right _ _) hlt.le, min_le_right _ _⟩⟩

theorem horizontal_taumod_pair_zero_velocity_iff (p : HorizontalThresholds) (e₁ e₂ : ℝ)
    (s : Vec2) :
    (∃ t₁ t₂ : ℝ, e₁ ≤ t₁ ∧ t₁ < t₂ ∧ t₂ ≤ e₂ ∧
        horizontalWCVTaumod p (s + t₁ • (0 : Vec2)) 0 ∧
        horizontalWCVTaumod p (s + t₂ • (0 : Vec2)) 0) ↔
      e₁ < e₂ ∧ sqNorm s ≤ p.distance ^ 2 := by
  simp only [smul_zero, add_zero, horizontalWCVTaumod_zero_velocity]
  constructor
  · rintro ⟨t₁, t₂, h₁, h₁₂, h₂, hs, _⟩
    exact ⟨by linarith, hs⟩
  · rintro ⟨h, hs⟩
    exact ⟨e₁, e₂, le_rfl, h, le_rfl, hs, hs⟩

/-- Two distinct 3D `taumod` warning times in the window iff the vertical interval is
nondegenerate and contains two distinct horizontal warning times. -/
theorem WCV_taumod_pair_iff_vertical (p : WellClearThresholds) (w : Lookahead) (s v : Vec3) :
    (∃ t₁ t₂ : ℝ, w.start ≤ t₁ ∧ t₁ < t₂ ∧ t₂ ≤ w.finish ∧
        WCVTaumod p (s + t₁ • v) v ∧ WCVTaumod p (s + t₂ • v) v) ↔
      ∃ t₁ t₂ : ℝ, (verticalInterval p.vertical w s.2 v.2).entry ≤ t₁ ∧ t₁ < t₂ ∧
        t₂ ≤ (verticalInterval p.vertical w s.2 v.2).exit ∧
        horizontalWCVTaumod p.horizontal (s.1 + t₁ • v.1) v.1 ∧
        horizontalWCVTaumod p.horizontal (s.1 + t₂ • v.1) v.1 := by
  set ve := verticalInterval p.vertical w s.2 v.2 with hve
  constructor
  · rintro ⟨t₁, t₂, h₁, h₁₂, h₂, w₁, w₂⟩
    have e₁ := (WCV_at_vertical_interval p _ w s v t₁ ⟨h₁, by linarith⟩).mp w₁
    have e₂ := (WCV_at_vertical_interval p _ w s v t₂ ⟨by linarith, h₂⟩).mp w₂
    exact ⟨t₁, t₂, e₁.2.1, h₁₂, e₂.2.2, e₁.1, e₂.1⟩
  · rintro ⟨t₁, t₂, h₁, h₁₂, h₂, w₁, w₂⟩
    have hb₁ := ve.entry_bounds
    have hb₂ := ve.exit_bounds
    have hin₁ : w.start ≤ t₁ ∧ t₁ ≤ w.finish := ⟨by linarith [hb₁.1], by linarith [hb₂.2]⟩
    have hin₂ : w.start ≤ t₂ ∧ t₂ ≤ w.finish := ⟨by linarith [hb₁.1], by linarith [hb₂.2]⟩
    refine ⟨t₁, t₂, hin₁.1, h₁₂, hin₂.2, ?_, ?_⟩
    · exact (WCV_at_vertical_interval p _ w s v t₁ hin₁).mpr ⟨w₁, h₁, by linarith⟩
    · exact (WCV_at_vertical_interval p _ w s v t₂ hin₂).mpr ⟨w₂, by linarith, h₂⟩

-- =========================================================================
-- Refinement of the computable detectors
-- =========================================================================

theorem horizontalTaumodStrictQ_iff (p : HorizontalThresholdsQ) (e1 e2 : ℚ) (s v : Vec2Q) :
    horizontalTaumodStrictQ p e1 e2 s v = true ↔
      ∃ t₁ t₂ : ℝ, (e1 : ℝ) ≤ t₁ ∧ t₁ < t₂ ∧ t₂ ≤ (e2 : ℝ) ∧
        horizontalWCVTaumod p.toReal (s.toReal + t₁ • v.toReal) v.toReal ∧
        horizontalWCVTaumod p.toReal (s.toReal + t₂ • v.toReal) v.toReal := by
  unfold horizontalTaumodStrictQ
  have hsR : sqNormQ s ≤ p.distance * p.distance ↔
      sqNorm s.toReal ≤ p.toReal.distance ^ 2 := by
    rw [← sqNormQ_toReal]; dsimp only [HorizontalThresholdsQ.toReal]; rw [sq]
    exact_mod_cast Iff.rfl
  by_cases hv : sqNormQ v = 0
  · have hvR : sqNorm v.toReal = 0 := by rw [← sqNormQ_toReal]; exact_mod_cast hv
    have hv0 : v.toReal = 0 := (sqNorm_eq_zero v.toReal).mp hvR
    rw [ite_eq_left hv, hv0, horizontal_taumod_pair_zero_velocity_iff, decide_eq_true_eq]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by exact_mod_cast h1, hsR.mp h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by exact_mod_cast h1, hsR.mpr h2⟩
  · have hvR : sqNorm v.toReal ≠ 0 := by rw [← sqNormQ_toReal]; exact_mod_cast hv
    have hvne : v.toReal ≠ 0 := fun h => hvR (by simp [h])
    have ha : 0 < sqNorm v.toReal := sqNorm_pos hvne
    rw [ite_eq_right hv, horizontal_taumod_pair_iff p.toReal _ _ s.toReal v.toReal hvne]
    dsimp only
    rw [decide_eq_true_eq]
    by_cases hd : 0 ≤ horizontalDeltaQ p s v
    · have hdR : 0 ≤ horizontalDelta p.toReal s.toReal v.toReal := by
        rw [← horizontalDeltaQ_toReal]; exact_mod_cast hd
      rw [lt_thetaD_pos_iff p.toReal s.toReal v.toReal hvne,
        quadRoot_neg_lt_iff (a := taumodA v.toReal) ha,
        quadRoot_neg_lt_thetaD_iff p.toReal s.toReal v.toReal hvne hdR]
      simp only [← horizontalDeltaQ_toReal]
      simp only [taumodA, taumodB, taumodC, HorizontalThresholdsQ.toReal,
        ← sqNormQ_toReal, ← dotQ_toReal, sq, mul_assoc]
      have hdc : (0 : ℝ) ≤ ((horizontalDeltaQ p s v : ℚ) : ℝ) := by exact_mod_cast hd
      simp only [hd, hdc, true_and]
      exact_mod_cast Iff.rfl
    · have hdR : ¬ 0 ≤ horizontalDelta p.toReal s.toReal v.toReal := by
        rw [← horizontalDeltaQ_toReal]; exact_mod_cast hd
      simp only [hd, hdR, false_and, and_false]

/-- Exact refinement of the computable strict 3D detector: it returns `true` iff the real
`WCVTaumod` warning holds at two distinct times of `[B, T]`. -/
theorem wcvTaumodStrictQ_iff_exists (p : WellClearThresholdsQ) (B T : ℚ) (hB : 0 ≤ B)
    (s v : Vec3Q) :
    wcvTaumodStrictQ p B T s v = true ↔
      ∃ t₁ t₂ : ℝ, (B : ℝ) ≤ t₁ ∧ t₁ < t₂ ∧ t₂ ≤ (T : ℝ) ∧
        WCVTaumod p.toReal (s.toReal + t₁ • v.toReal) v.toReal ∧
        WCVTaumod p.toReal (s.toReal + t₂ • v.toReal) v.toReal := by
  unfold wcvTaumodStrictQ
  by_cases hlt : B < T
  · have hBR : (0 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
    have hltR : (B : ℝ) < (T : ℝ) := by exact_mod_cast hlt
    let w : Lookahead := ⟨(B : ℝ), (T : ℝ), hBR, hltR⟩
    have hve := verticalIntervalQ_toReal p.vertical B T hB hlt s.2 v.2
    have key := WCV_taumod_pair_iff_vertical p.toReal w s.toReal v.toReal
    rw [ite_eq_left hlt]
    dsimp only
    rw [horizontalTaumodStrictQ_iff, hve.1, hve.2]
    exact key.symm
  · rw [ite_eq_right hlt]
    simp only [Bool.false_eq_true, false_iff]
    rintro ⟨t₁, t₂, h₁, h₁₂, h₂, _⟩
    exact hlt (by exact_mod_cast (lt_of_le_of_lt h₁ (lt_of_lt_of_le h₁₂ h₂)))

/-- Exact refinement for the computable strict threshold alertor. -/
theorem threshAlertStrictQ_iff (cfg : AlertLevelConfigQ) (s v : Vec3Q) :
    threshAlertStrictQ cfg s v = true ↔ threshAlertStrict cfg.toReal s.toReal v.toReal := by
  unfold threshAlertStrictQ
  rw [wcvTaumodStrictQ_iff_exists cfg.thresholds 0 cfg.alertingTime le_rfl s v,
    threshAlertStrict_iff_exists_two]
  simp only [Rat.cast_zero]
  rfl

theorem alertLevelStrictRevQ_eq (levels : List AlertLevelConfigQ) (s v : Vec3Q) :
    alertLevelStrictRevQ levels s v =
      alertLevelStrictRev (levels.map AlertLevelConfigQ.toReal) s.toReal v.toReal := by
  induction levels with
  | nil => rfl
  | cons cfg rest ih =>
      classical
      unfold alertLevelStrictRevQ alertLevelStrictRev
      by_cases h : threshAlertStrictQ cfg s v = true
      · have hR : threshAlertStrict cfg.toReal s.toReal v.toReal :=
          (threshAlertStrictQ_iff cfg s v).mp h
        simp [h, hR]
      · have hR : ¬ threshAlertStrict cfg.toReal s.toReal v.toReal :=
          fun hr => h ((threshAlertStrictQ_iff cfg s v).mpr hr)
        have hf : threshAlertStrictQ cfg s v = false := Bool.eq_false_iff.mpr h
        simp [hf, hR, ih]

/-- Exact refinement theorem for the computable multi-level strict alertor
`alertLevelStrictQ`. -/
theorem alertLevelStrictQ_eq (levels : List AlertLevelConfigQ) (s v : Vec3Q) :
    alertLevelStrictQ levels s v =
      alertLevelStrict (levels.map AlertLevelConfigQ.toReal) s.toReal v.toReal := by
  unfold alertLevelStrictQ alertLevelStrict
  rw [← List.map_reverse, alertLevelStrictRevQ_eq]

end Daidalus

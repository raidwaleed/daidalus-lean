module

public import Daidalus.ComputableCore
public import Daidalus.Alerting
public import Mathlib.Data.Rat.Cast.Order

@[expose] public section

/-!
# Exact refinement proof: computable `Rat` `WCVTaumod` ↔ real-valued `ℝ` specification

Links the zero-dependency executable implementation in `Daidalus.ComputableCore`
(`wcvTaumodDetectQ`, `alertLevelQ`) to the real-valued NASA DAIDALUS specification
(`WCVTaumodDetection`, `alertLevel`) via exact bidirectional equivalence (`iff`),
using only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace Daidalus

def Vec2Q.toReal (u : Vec2Q) : Vec2 := ((u.1 : ℝ), (u.2 : ℝ))
def Vec3Q.toReal (u : Vec3Q) : Vec3 := (u.1.toReal, (u.2 : ℝ))

def HorizontalThresholdsQ.toReal (p : HorizontalThresholdsQ) : HorizontalThresholds where
  time := (p.time : ℝ)
  distance := (p.distance : ℝ)
  time_nonneg := by exact_mod_cast p.time_nonneg
  distance_pos := by exact_mod_cast p.distance_pos

def VerticalThresholdsQ.toReal (p : VerticalThresholdsQ) : VerticalThresholds where
  time := (p.time : ℝ)
  altitude := (p.altitude : ℝ)
  time_nonneg := by exact_mod_cast p.time_nonneg
  altitude_pos := by exact_mod_cast p.altitude_pos

def WellClearThresholdsQ.toReal (p : WellClearThresholdsQ) : WellClearThresholds where
  horizontal := p.horizontal.toReal
  vertical := p.vertical.toReal

def AlertLevelConfigQ.toReal (cfg : AlertLevelConfigQ) : AlertLevelConfig where
  thresholds := cfg.thresholds.toReal
  alertingTime := ⟨(cfg.alertingTime : ℝ), by exact_mod_cast cfg.alertingTime_pos⟩

-- =========================================================================
-- Coercion preservation lemmas (ℚ → ℝ)
-- =========================================================================

@[simp] theorem absQ_toReal (x : ℚ) : (absQ x : ℝ) = |(x : ℝ)| := by
  unfold absQ
  by_cases h : x < 0
  · have hR : (x : ℝ) < 0 := by exact_mod_cast h
    simp [h, abs_of_neg hR]
  · have hR : 0 ≤ (x : ℝ) := by exact_mod_cast le_of_not_gt h
    simp [h, abs_of_nonneg hR]

@[simp] theorem dotQ_toReal (s v : Vec2Q) :
    (dotQ s v : ℝ) = dot s.toReal v.toReal := by
  simp [dotQ, dot, Vec2Q.toReal]

@[simp] theorem sqNormQ_toReal (s : Vec2Q) :
    (sqNormQ s : ℝ) = sqNorm s.toReal := by
  simp [sqNormQ, sqNorm]

@[simp] theorem detQ_toReal (s v : Vec2Q) :
    (detQ s v : ℝ) = det s.toReal v.toReal := by
  simp [detQ, det, Vec2Q.toReal]

@[simp] theorem advance2Q_toReal (s v : Vec2Q) (t : ℚ) :
    (advance2Q s v t).toReal = s.toReal + (t : ℝ) • v.toReal := by
  ext <;> simp [advance2Q, Vec2Q.toReal, smul_eq_mul]

@[simp] theorem horizontalDeltaQ_toReal (p : HorizontalThresholdsQ) (s v : Vec2Q) :
    (horizontalDeltaQ p s v : ℝ) = horizontalDelta p.toReal s.toReal v.toReal := by
  simp [horizontalDeltaQ, horizontalDelta, HorizontalThresholdsQ.toReal, sq]

@[simp] theorem horizontalTCAQ_toReal (s v : Vec2Q) :
    (horizontalTCAQ s v : ℝ) = horizontalTCA s.toReal v.toReal := by
  simp [horizontalTCAQ, horizontalTCA]

@[simp] theorem tauModDefQ_toReal (p : HorizontalThresholdsQ) (s v : Vec2Q) :
    (tauModDefQ p s v : ℝ) = tauModDef p.toReal s.toReal v.toReal := by
  simp [tauModDefQ, tauModDef, HorizontalThresholdsQ.toReal, sq]

@[simp] theorem timeToCoaltitudeQ_toReal (sz vz : ℚ) :
    (timeToCoaltitudeQ sz vz : ℝ) = timeToCoaltitude (sz : ℝ) (vz : ℝ) := by
  unfold timeToCoaltitudeQ timeToCoaltitude
  by_cases h : sz * vz < 0
  · have hR : (sz : ℝ) * (vz : ℝ) < 0 := by exact_mod_cast h
    simp [h, hR]
  · have hR : ¬ (sz : ℝ) * (vz : ℝ) < 0 := by exact_mod_cast h
    simp [h, hR]

@[simp] theorem thetaHQ_toReal (height sz vz eps : ℚ) :
    (thetaHQ height sz vz eps : ℝ) = thetaH (height : ℝ) (sz : ℝ) (vz : ℝ) (eps : ℝ) := by
  unfold thetaHQ thetaH
  by_cases h : vz < 0
  · have hR : (vz : ℝ) < 0 := by exact_mod_cast h
    simp [h, hR]
  · have hR : ¬ (vz : ℝ) < 0 := by exact_mod_cast h
    simp [h, hR]

theorem coaltEntryExitQ_toReal (p : VerticalThresholdsQ) (sz vz : ℚ) :
    ((coaltEntryExitQ p sz vz).1 : ℝ) = (coaltEntryExit p.toReal (sz : ℝ) (vz : ℝ)).1 ∧
    ((coaltEntryExitQ p sz vz).2 : ℝ) = (coaltEntryExit p.toReal (sz : ℝ) (vz : ℝ)).2 := by
  unfold coaltEntryExitQ coaltEntryExit
  simp [VerticalThresholdsQ.toReal]

theorem verticalWCVBoolQ_iff (p : VerticalThresholdsQ) (sz vz : ℚ) :
    verticalWCVBoolQ p sz vz = true ↔ verticalWCV p.toReal (sz : ℝ) (vz : ℝ) := by
  unfold verticalWCVBoolQ verticalWCV
  rw [decide_eq_true_eq]
  simp only [VerticalThresholdsQ.toReal, ← absQ_toReal, ← timeToCoaltitudeQ_toReal]
  exact_mod_cast Iff.rfl

theorem verticalIntervalQ_toReal (p : VerticalThresholdsQ) (B T : ℚ)
    (hB : 0 ≤ B) (hBT : B < T) (sz vz : ℚ) :
    let w : Lookahead := ⟨(B : ℝ), (T : ℝ), by exact_mod_cast hB, by exact_mod_cast hBT⟩
    ((verticalIntervalQ p B T sz vz).1 : ℝ) = (verticalInterval p.toReal w (sz : ℝ) (vz : ℝ)).entry ∧
    ((verticalIntervalQ p B T sz vz).2 : ℝ) = (verticalInterval p.toReal w (sz : ℝ) (vz : ℝ)).exit := by
  classical
  intro w
  unfold verticalIntervalQ verticalInterval
  by_cases hv : vz = 0
  · have hvR : (vz : ℝ) = 0 := by exact_mod_cast hv
    rw [ite_eq_left hv, ite_eq_left hvR]
    by_cases hsz : absQ sz ≤ p.altitude
    · have hszR : |(sz : ℝ)| ≤ p.toReal.altitude := by
        rw [← absQ_toReal]; dsimp only [VerticalThresholdsQ.toReal]; exact_mod_cast hsz
      rw [ite_eq_left hsz, ite_eq_left hszR]
      simp [EntryExit.whole, w]
    · have hszR : ¬ |(sz : ℝ)| ≤ p.toReal.altitude := by
        rw [← absQ_toReal]; dsimp only [VerticalThresholdsQ.toReal]; exact_mod_cast hsz
      rw [ite_eq_right hsz, ite_eq_right hszR]
      simp [EntryExit.empty, w]
  · have hvR : (vz : ℝ) ≠ 0 := by exact_mod_cast hv
    rw [ite_eq_right hv, ite_eq_right hvR]
    have hce := coaltEntryExitQ_toReal p sz vz
    by_cases ho : T < (coaltEntryExitQ p sz vz).1 ∨ (coaltEntryExitQ p sz vz).2 < B
    · have hoR : w.finish < (coaltEntryExit p.toReal (sz : ℝ) (vz : ℝ)).1 ∨
          (coaltEntryExit p.toReal (sz : ℝ) (vz : ℝ)).2 < w.start := by
        rw [← hce.1, ← hce.2]
        dsimp only [w]
        exact_mod_cast ho
      rw [ite_eq_left ho, dite_eq_left hoR]
      simp [EntryExit.empty, w]
    · have hoR : ¬ (w.finish < (coaltEntryExit p.toReal (sz : ℝ) (vz : ℝ)).1 ∨
          (coaltEntryExit p.toReal (sz : ℝ) (vz : ℝ)).2 < w.start) := by
        rw [← hce.1, ← hce.2]
        dsimp only [w]
        exact_mod_cast ho
      rw [ite_eq_right ho, dite_eq_right hoR]
      simp [w, hce.1, hce.2]

-- =========================================================================
-- Core sqrt-elimination theorem and exact refinement proofs
-- =========================================================================

/-- Exact algebraic sqrt-elimination lemma:
for an upward parabola `a*x^2 + b*x + c` (`0 < a`) with nonnegative discriminant,
its lower root satisfies `quadRoot a b c (-1) ≤ H` iff either `H` is at/past the
vertex (`0 ≤ 2*a*H + b`) or `a*H^2 + b*H + c ≤ 0`. -/
theorem quadRoot_neg_le_iff {a b c H : ℝ} (ha : 0 < a) (hd : 0 ≤ discr a b c) :
    quadRoot a b c (-1) ≤ H ↔ 0 ≤ 2 * a * H + b ∨ a * H ^ 2 + b * H + c ≤ 0 := by
  have ha2 : 0 < 2 * a := by linarith
  have hsq := Real.sq_sqrt hd
  have hr := Real.sqrt_nonneg (discr a b c)
  have hident : (2 * a * H + b) ^ 2 - discr a b c = 4 * a * (a * H ^ 2 + b * H + c) := by
    unfold discr
    ring
  unfold quadRoot
  rw [div_le_iff₀ ha2]
  constructor
  · intro h
    by_cases hv : 0 ≤ 2 * a * H + b
    · exact Or.inl hv
    · apply Or.inr
      have hpos : 0 < -(2 * a * H + b) := by linarith
      have hle_r : -(2 * a * H + b) ≤ Real.sqrt (discr a b c) := by linarith
      have hsq_le : (-(2 * a * H + b)) ^ 2 ≤ discr a b c := by nlinarith
      nlinarith
  · rintro (hv | hq)
    · linarith
    · have hsq_le : (2 * a * H + b) ^ 2 ≤ discr a b c := by nlinarith
      nlinarith

theorem horizontalWCVTaumodBoolQ_iff (p : HorizontalThresholdsQ) (s v : Vec2Q) :
    horizontalWCVTaumodBoolQ p s v = true ↔
      horizontalWCVTaumod p.toReal s.toReal v.toReal := by
  rw [horizontal_WCV_taumod_rew]
  unfold horizontalWCVTaumodBoolQ
  by_cases hs : sqNormQ s ≤ p.distance * p.distance
  · have hsR : sqNorm s.toReal ≤ p.toReal.distance ^ 2 := by
      rw [← sqNormQ_toReal]; dsimp only [HorizontalThresholdsQ.toReal]; rw [sq]; exact_mod_cast hs
    simp [hs, hsR]
  · have hsR : ¬ sqNorm s.toReal ≤ p.toReal.distance ^ 2 := by
      rw [← sqNormQ_toReal]; dsimp only [HorizontalThresholdsQ.toReal]; rw [sq]; exact_mod_cast hs
    rw [ite_eq_right hs]
    dsimp only
    by_cases hdot : dotQ s v < 0
    · have hdotR : dot s.toReal v.toReal < 0 := by
        rw [← dotQ_toReal]; exact_mod_cast hdot
      rw [ite_eq_left hdot, decide_eq_true_eq]
      simp only [hsR, false_or, hdotR, true_and, tau_mod_eq p.toReal s.toReal v.toReal (ne_of_lt hdotR)]
      rw [← tauModDefQ_toReal, ← horizontalTCAQ_toReal, ← advance2Q_toReal, ← sqNormQ_toReal]
      simp only [HorizontalThresholdsQ.toReal, sq]
      exact_mod_cast Iff.rfl
    · have hdotR : ¬ dot s.toReal v.toReal < 0 := by
        rw [← dotQ_toReal]; exact_mod_cast hdot
      rw [ite_eq_right hdot]
      simp [hsR, hdotR]

theorem horizontalTaumodDetectQ_iff (p : HorizontalThresholdsQ) (H : ℚ) (hH : 0 < H)
    (s v : Vec2Q) :
    horizontalTaumodDetectQ p H s v = true ↔
      (horizontalTaumodInterval p.toReal ⟨(H : ℝ), by exact_mod_cast hH⟩ s.toReal v.toReal).Nonempty := by
  have hHR : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH
  let Hpos : PositiveHorizon := ⟨(H : ℝ), hHR⟩
  rw [horizontal_taumod_detection_correct p.toReal Hpos s.toReal v.toReal]
  unfold horizontalTaumodDetectQ
  by_cases hs : sqNormQ s ≤ p.distance * p.distance
  · have hsR : sqNorm s.toReal ≤ p.toReal.distance ^ 2 := by
      rw [← sqNormQ_toReal]; dsimp only [HorizontalThresholdsQ.toReal]; rw [sq]; exact_mod_cast hs
    rw [ite_eq_left hs]
    simp only [true_iff]
    refine ⟨0, ⟨le_rfl, hHR.le⟩, ?_⟩
    rw [horizontal_WCV_taumod_rew]
    exact Or.inl (by simpa using hsR)
  · have hsR : ¬ sqNorm s.toReal ≤ p.toReal.distance ^ 2 := by
      rw [← sqNormQ_toReal]; dsimp only [HorizontalThresholdsQ.toReal]; rw [sq]; exact_mod_cast hs
    rw [ite_eq_right hs]
    by_cases hv : sqNormQ v = 0
    · have hvR : sqNorm v.toReal = 0 := by rw [← sqNormQ_toReal]; exact_mod_cast hv
      have hv0 : v.toReal = 0 := (sqNorm_eq_zero v.toReal).mp hvR
      rw [ite_eq_left hv]
      simp only [Bool.false_eq_true, false_iff]
      rintro ⟨t, _, hw⟩
      rw [hv0, smul_zero, add_zero, horizontalWCVTaumod_zero_velocity] at hw
      exact hsR hw
    · have hvR : sqNorm v.toReal ≠ 0 := by rw [← sqNormQ_toReal]; exact_mod_cast hv
      have hvne : v.toReal ≠ 0 := fun h => hvR (by simp [h])
      rw [ite_eq_right hv]
      by_cases hdot : 0 ≤ dotQ s v
      · have hdotR : 0 ≤ dot s.toReal v.toReal := by
          rw [← dotQ_toReal]; exact_mod_cast hdot
        rw [ite_eq_left hdot]
        simp only [Bool.false_eq_true, false_iff]
        rintro ⟨t, ht, hw⟩
        exact horizontal_taumod_no_future_nonneg_dot p.toReal s.toReal v.toReal t ht.1 hsR hdotR hw
      · have hdotR : dot s.toReal v.toReal < 0 := by
          rw [← dotQ_toReal]; exact_mod_cast lt_of_not_ge hdot
        rw [ite_eq_right hdot]
        by_cases hd : horizontalDeltaQ p s v < 0
        · have hdR : horizontalDelta p.toReal s.toReal v.toReal < 0 := by
            rw [← horizontalDeltaQ_toReal]; exact_mod_cast hd
          rw [ite_eq_left hd]
          simp only [Bool.false_eq_true, false_iff]
          rintro ⟨t, _, hw⟩
          have hd' := ((horizontal_taumod_unbounded p.toReal s.toReal v.toReal t hvne).mp hw).1
          linarith
        · have hdR : 0 ≤ horizontalDelta p.toReal s.toReal v.toReal := by
            rw [← horizontalDeltaQ_toReal]; exact_mod_cast le_of_not_gt hd
          rw [ite_eq_right hd]
          dsimp only
          rw [decide_eq_true_eq]
          have ha_pos : 0 < taumodA v.toReal := sqNorm_pos hvne
          have hdiscr : 0 ≤ discr (taumodA v.toReal) (taumodB p.toReal s.toReal v.toReal)
              (taumodC p.toReal s.toReal v.toReal) :=
            taumod_discr_nonneg_of_delta p.toReal s.toReal v.toReal hdR
          have hord := taumod_roots_order p.toReal s.toReal v.toReal hvne hdR
          have hk := thetaD_brackets_tca p.toReal s.toReal v.toReal hvne
          have htca_pos : 0 < horizontalTCA s.toReal v.toReal := by
            rw [← tcpa_eq_horizontalTCA]
            exact tcpa_pos_of_converging hdotR
          have htheta1_pos : 0 < thetaD p.toReal s.toReal v.toReal 1 :=
            lt_of_lt_of_le htca_pos hk.2
          have hr_le_theta : quadRoot (taumodA v.toReal) (taumodB p.toReal s.toReal v.toReal)
              (taumodC p.toReal s.toReal v.toReal) (-1) ≤ thetaD p.toReal s.toReal v.toReal 1 :=
            le_trans hord.1 (le_trans hk.1 hk.2)
          have hcast_cond :
              (0 ≤ 2 * sqNormQ v * H + (2 * dotQ s v + p.time * sqNormQ v) ∨
                sqNormQ v * H * H + (2 * dotQ s v + p.time * sqNormQ v) * H +
                  (sqNormQ s + p.time * dotQ s v - p.distance * p.distance) ≤ 0) ↔
              (0 ≤ 2 * taumodA v.toReal * (H : ℝ) + taumodB p.toReal s.toReal v.toReal ∨
                taumodA v.toReal * (H : ℝ) ^ 2 + taumodB p.toReal s.toReal v.toReal * (H : ℝ) +
                  taumodC p.toReal s.toReal v.toReal ≤ 0) := by
            simp only [taumodA, taumodB, taumodC, HorizontalThresholdsQ.toReal,
              ← sqNormQ_toReal, ← dotQ_toReal, sq, mul_assoc]
            exact_mod_cast Iff.rfl
          rw [hcast_cond, ← quadRoot_neg_le_iff ha_pos hdiscr]
          constructor
          · intro hleH
            let t := max 0 (quadRoot (taumodA v.toReal) (taumodB p.toReal s.toReal v.toReal)
              (taumodC p.toReal s.toReal v.toReal) (-1))
            refine ⟨t, ⟨le_max_left _ _, max_le hHR.le hleH⟩, ?_⟩
            rw [horizontal_taumod_unbounded p.toReal s.toReal v.toReal t hvne]
            exact ⟨hdR, le_max_right _ _, max_le htheta1_pos.le hr_le_theta⟩
          · rintro ⟨t, ht, hw⟩
            have hu := (horizontal_taumod_unbounded p.toReal s.toReal v.toReal t hvne).mp hw
            exact le_trans hu.2.1 ht.2

/-- Exact bidirectional refinement theorem between the computable rational detector
`wcvTaumodDetectQ` and the noncomputable real-valued specification `WCVTaumodDetection`. -/
theorem wcvTaumodDetectQ_iff (p : WellClearThresholdsQ) (B T : ℚ)
    (hB : 0 ≤ B) (hT : 0 < T) (s v : Vec3Q) :
    wcvTaumodDetectQ p B T s v = true ↔
      WCVTaumodDetection p.toReal (B : ℝ) (by exact_mod_cast hB)
        ⟨(T : ℝ), by exact_mod_cast hT⟩ s.toReal v.toReal := by
  classical
  have hBR : (0 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
  have hTR : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
  unfold wcvTaumodDetectQ WCVTaumodDetection WCVDetection
  by_cases he : B = T
  · have heR : (B : ℝ) = (T : ℝ) := by exact_mod_cast he
    rw [ite_eq_left he, dite_eq_left heR, Bool.and_eq_true]
    rw [horizontalWCVTaumodBoolQ_iff, verticalWCVBoolQ_iff]
    simp only [WCV, Vec3Q.toReal, WellClearThresholdsQ.toReal, advance2Q_toReal,
      horizontalWCVTaumod, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    push_cast
    rfl
  · have heR : (B : ℝ) ≠ (T : ℝ) := by exact_mod_cast he
    rw [ite_eq_right he, dite_eq_right heR]
    by_cases hr : T < B
    · have hrR : (T : ℝ) < (B : ℝ) := by exact_mod_cast hr
      rw [ite_eq_left hr, dite_eq_left hrR]
      simp
    · have hrR : ¬ (T : ℝ) < (B : ℝ) := by exact_mod_cast hr
      have hBT : B < T := lt_of_le_of_ne (le_of_not_gt hr) he
      rw [ite_eq_right hr, dite_eq_right hrR]
      let w : Lookahead := ⟨(B : ℝ), (T : ℝ), hBR, by exact_mod_cast hBT⟩
      have hve := verticalIntervalQ_toReal p.vertical B T hB hBT s.2 v.2
      change (let ve := verticalIntervalQ p.vertical B T s.2 v.2
        if ve.2 < ve.1 then false
        else if ve.1 = ve.2 then
          horizontalWCVTaumodBoolQ p.horizontal (advance2Q s.1 v.1 ve.1) v.1
        else
          horizontalTaumodDetectQ p.horizontal (ve.2 - ve.1) (advance2Q s.1 v.1 ve.1) v.1) = true ↔
        (WCVInterval p.toReal (taumodTimeVariable p.toReal.horizontal)
          (horizontalTaumodInterval p.toReal.horizontal) w s.toReal v.toReal).Nonempty
      dsimp only [WCVInterval, assembleWCVInterval]
      set veQ := verticalIntervalQ p.vertical B T s.2 v.2
      set veR := verticalInterval p.toReal.vertical w s.toReal.2 v.toReal.2
      have hve1 : (veQ.1 : ℝ) = veR.entry := hve.1
      have hve2 : (veQ.2 : ℝ) = veR.exit := hve.2
      by_cases hrev : veQ.2 < veQ.1
      · have hrevR : veR.exit < veR.entry := by rw [← hve1, ← hve2]; exact_mod_cast hrev
        rw [ite_eq_left hrev, dite_eq_left hrevR]
        simp only [Bool.false_eq_true, false_iff, EntryExit.Nonempty, EntryExit.empty]
        exact not_le.mpr w.valid
      · have hrevR : ¬ veR.exit < veR.entry := by rw [← hve1, ← hve2]; exact_mod_cast hrev
        rw [ite_eq_right hrev, dite_eq_right hrevR]
        by_cases hsing : veQ.1 = veQ.2
        · have hsingR : veR.entry = veR.exit := by rw [← hve1, ← hve2]; exact_mod_cast hsing
          rw [ite_eq_left hsing, horizontalWCVTaumodBoolQ_iff]
          have hadv : (advance2Q s.1 v.1 veQ.1).toReal = s.toReal.1 + veR.entry • v.toReal.1 := by
            rw [advance2Q_toReal, hve1]; rfl
          rw [hadv]
          by_cases hh : horizontalWCV p.toReal.horizontal (taumodTimeVariable p.toReal.horizontal)
              (s.toReal.1 + veR.entry • v.toReal.1) v.toReal.1
          · have hone : veR.entry = veR.exit ∧
                horizontalWCV p.toReal.horizontal (taumodTimeVariable p.toReal.horizontal)
                  (s.toReal.1 + veR.entry • v.toReal.1) v.toReal.1 := ⟨hsingR, hh⟩
            rw [dite_eq_left hone]
            exact iff_of_true hh le_rfl
          · have hnone : ¬ (veR.entry = veR.exit ∧
                horizontalWCV p.toReal.horizontal (taumodTimeVariable p.toReal.horizontal)
                  (s.toReal.1 + veR.entry • v.toReal.1) v.toReal.1) := fun h => hh h.2
            rw [dite_eq_right hnone, dite_eq_left hsingR]
            exact iff_of_false hh (by
              change ¬ w.finish ≤ w.start
              exact not_le.mpr w.valid)
        · have hsingR : veR.entry ≠ veR.exit := by rw [← hve1, ← hve2]; exact_mod_cast hsing
          have hltQ : veQ.1 < veQ.2 := lt_of_le_of_ne (le_of_not_gt hrev) hsing
          have hposQ : 0 < veQ.2 - veQ.1 := sub_pos.mpr hltQ
          have hnone : ¬ (veR.entry = veR.exit ∧
              horizontalWCV p.toReal.horizontal (taumodTimeVariable p.toReal.horizontal)
                (s.toReal.1 + veR.entry • v.toReal.1) v.toReal.1) := fun h => hsingR h.1
          rw [ite_eq_right hsing, dite_eq_right hnone, dite_eq_right hsingR]
          rw [horizontalTaumodDetectQ_iff p.horizontal (veQ.2 - veQ.1) hposQ
            (advance2Q s.1 v.1 veQ.1) v.1]
          have hdur_eq : (⟨((veQ.2 - veQ.1 : ℚ) : ℝ), by exact_mod_cast hposQ⟩ : PositiveHorizon) =
              veR.positiveDuration (lt_of_le_of_ne (le_of_not_gt hrevR) hsingR) := by
            apply Subtype.ext
            change ((veQ.2 - veQ.1 : ℚ) : ℝ) = veR.exit - veR.entry
            rw [← hve1, ← hve2]
            push_cast
            rfl
          have hadv : (advance2Q s.1 v.1 veQ.1).toReal = s.toReal.1 + veR.entry • v.toReal.1 := by
            rw [advance2Q_toReal, hve1]; rfl
          rw [hdur_eq, hadv]
          simp only [EntryExit.Nonempty, EntryExit.shiftInside, WellClearThresholdsQ.toReal,
            Vec3Q.toReal]
          constructor <;> intro h <;> linarith

/-- End-to-end refinement theorem: the computable `Rat` detector returns `true` if and only if
there exists a real time `t ∈ [B, T]` at which 3D `WCVTaumod` is violated. -/
theorem wcvTaumodDetectQ_iff_exists (p : WellClearThresholdsQ) (B T : ℚ)
    (hB : 0 ≤ B) (hT : 0 < T) (s v : Vec3Q) :
    wcvTaumodDetectQ p B T s v = true ↔
      ∃ t : ℝ, ((B : ℝ) ≤ t ∧ t ≤ (T : ℝ)) ∧
        WCVTaumod p.toReal (s.toReal + t • v.toReal) v.toReal := by
  rw [wcvTaumodDetectQ_iff p B T hB hT s v, WCV_taumod_detection_all_windows_correct]

theorem threshAlertQ_iff (cfg : AlertLevelConfigQ) (s v : Vec3Q) :
    threshAlertQ cfg s v = true ↔ threshAlert cfg.toReal s.toReal v.toReal := by
  unfold threshAlertQ threshAlert
  simpa [AlertLevelConfigQ.toReal] using
    wcvTaumodDetectQ_iff cfg.thresholds 0 cfg.alertingTime le_rfl cfg.alertingTime_pos s v

theorem alertLevelRevQ_eq (levels : List AlertLevelConfigQ) (s v : Vec3Q) :
    alertLevelRevQ levels s v = alertLevelRev (levels.map AlertLevelConfigQ.toReal) s.toReal v.toReal := by
  induction levels with
  | nil => rfl
  | cons cfg rest ih =>
      classical
      unfold alertLevelRevQ alertLevelRev
      by_cases h : threshAlertQ cfg s v = true
      · have hR : threshAlert cfg.toReal s.toReal v.toReal := (threshAlertQ_iff cfg s v).mp h
        simp [h, hR]
      · have hR : ¬ threshAlert cfg.toReal s.toReal v.toReal :=
          fun hr => h ((threshAlertQ_iff cfg s v).mpr hr)
        have hf : threshAlertQ cfg s v = false := Bool.eq_false_iff.mpr h
        simp [hf, hR, ih]

/-- Exact refinement theorem for the computable multi-level threshold alertor `alertLevelQ`. -/
theorem alertLevelQ_eq (levels : List AlertLevelConfigQ) (s v : Vec3Q) :
    alertLevelQ levels s v = alertLevel (levels.map AlertLevelConfigQ.toReal) s.toReal v.toReal := by
  unfold alertLevelQ alertLevel
  rw [← List.map_reverse, alertLevelRevQ_eq]

end Daidalus

module

public import Daidalus.HorizontalTaumod

@[expose] public section

/-!
# Horizontal range/range-rate (`safe_tau`) well-clear detector

Independent real-valued translation of NASA DAIDALUS `PVS/WellClear/horizontal_WCV_tau.pvs`.
Unlike `tcpa`, `taumod`, and `tep`, the `safe_tau` well-clear volume is **not locally convex**
whenever `TAU > 0`, so its interval algorithm is sound (`horizontal_WCV_tau_interval_sound`)
rather than exact (`horizontal_interval_correct?`). See `SOURCE_MAP.md` and `NOTICE.md`.
-/

namespace Daidalus

/-- PVS `horizontal_WCV_tau.safe_tau`. -/
noncomputable def safeTau (s v : Vec2) : ℝ :=
  if dot s v < 0 then tau s v else -1

/-- Port of the PVS `safe_tau_timevar` subtype judgement. -/
theorem safe_tau_timevar (s v : Vec2) (h : 0 < dot s v) : safeTau s v < 0 := by
  have hn : ¬ dot s v < 0 := not_lt.mpr h.le
  simp [safeTau, hn]

noncomputable def safeTauTimeVariable : TimeVariable :=
  ⟨safeTau, safe_tau_timevar⟩

/-- Port of the PVS `safe_tau_pre_timevar` subtype judgement. -/
theorem safe_tau_pre_timevar (p : HorizontalThresholds) :
    preTimeVariable p safeTauTimeVariable := by
  intro s v hp
  change 0 < safeTau s v
  simp only [safeTau, hp.1, ↓reduceIte, tau]
  have hspos : 0 < sqNorm s := lt_of_le_of_lt (sq_nonneg p.distance) hp.2.1
  exact div_pos_of_neg_of_neg (neg_neg_of_pos hspos) hp.1

/-- Port of PVS `horizontal_WCV_tau.safe_tau_symm`. -/
theorem safe_tau_symm : safeTauTimeVariable.Symmetric := by
  intro s v
  change safeTau s v = safeTau (-s) (-v)
  simp [safeTau, tau]

/-- Port of PVS `horizontal_WCV_tau`. -/
def horizontalWCVTau (p : HorizontalThresholds) (s v : Vec2) : Prop :=
  horizontalWCV p safeTauTimeVariable s v

/-- Port of PVS `horizontal_WCV_tau_symm`. -/
theorem horizontal_WCV_tau_symm (p : HorizontalThresholds) (s v : Vec2) :
    horizontalWCVTau p s v ↔ horizontalWCVTau p (-s) (-v) :=
  horizontal_WCV_symm p safeTauTimeVariable safe_tau_symm s v

/-- Port of PVS `horizontal_WCV_tau_rew`. -/
theorem horizontal_WCV_tau_rew (p : HorizontalThresholds) (s v : Vec2) :
    horizontalWCVTau p s v ↔
      (sqNorm s ≤ p.distance ^ 2 ∨
        (dot s v < 0 ∧ sqNorm (s + horizontalTCA s v • v) ≤ p.distance ^ 2 ∧
          tau s v ≤ p.time)) := by
  constructor
  · intro hw
    by_cases hins : sqNorm s ≤ p.distance ^ 2
    · exact Or.inl hins
    · have hc := horizontalWCV_converging p safeTauTimeVariable s v hins hw
      rcases hw with h | ⟨hmiss, _, htime⟩
      · exact False.elim (hins h)
      · have htau : safeTauTimeVariable s v = tau s v := by
          change safeTau s v = tau s v
          simp [safeTau, hc]
        exact Or.inr ⟨hc, by simpa only [tcpa_eq_horizontalTCA] using hmiss, htau ▸ htime⟩
  · rintro (h | ⟨hc, hmiss, htime⟩)
    · exact Or.inl h
    · by_cases hins : sqNorm s ≤ p.distance ^ 2
      · exact Or.inl hins
      · have hp : preLe p s v :=
          ⟨hc, lt_of_not_ge hins, by simpa only [tcpa_eq_horizontalTCA] using hmiss⟩
        have hpos := safe_tau_pre_timevar p s v hp
        have htau : safeTauTimeVariable s v = tau s v := by
          change safeTau s v = tau s v
          simp [safeTau, hc]
        exact Or.inr ⟨by simpa only [tcpa_eq_horizontalTCA] using hmiss,
          hpos.le, htau.symm ▸ htime⟩

/-- Quadratic coefficients `(a, b, c)` governing `tau(s + t•v, v) ≤ TAU`. -/
def tauA (v : Vec2) : ℝ := sqNorm v

def tauB (p : HorizontalThresholds) (s v : Vec2) : ℝ :=
  2 * dot s v + p.time * sqNorm v

def tauC (p : HorizontalThresholds) (s v : Vec2) : ℝ :=
  sqNorm s + p.time * dot s v

theorem tau_quad_eval (p : HorizontalThresholds) (s v : Vec2) (t : ℝ) :
    tauA v * t ^ 2 + tauB p s v * t + tauC p s v =
      sqNorm (s + t • v) + p.time * dot (s + t • v) v := by
  unfold tauA tauB tauC
  rw [sqNorm_advance, dot_advance]
  ring

theorem tau_discr_eq (p : HorizontalThresholds) (s v : Vec2) :
    discr (tauA v) (tauB p s v) (tauC p s v) =
      p.time ^ 2 * (sqNorm v) ^ 2 - 4 * (det s v) ^ 2 := by
  unfold discr tauA tauB tauC det sqNorm dot
  ring

theorem tau_upper_root_le_tca (p : HorizontalThresholds) (s v : Vec2) (hv : v ≠ 0)
    (hd : 0 ≤ discr (tauA v) (tauB p s v) (tauC p s v)) :
    quadRoot (tauA v) (tauB p s v) (tauC p s v) 1 ≤ horizontalTCA s v := by
  have ha := sqNorm_pos hv
  have ha2 : 0 < 2 * sqNorm v := by linarith
  have htau_v : 0 ≤ p.time * sqNorm v := mul_nonneg p.time_nonneg ha.le
  set d := discr (tauA v) (tauB p s v) (tauC p s v)
  have hdeq : d = p.time ^ 2 * (sqNorm v) ^ 2 - 4 * (det s v) ^ 2 := tau_discr_eq p s v
  have hsqR := Real.sq_sqrt hd
  have hrR := Real.sqrt_nonneg d
  have hle_tv : Real.sqrt d ≤ p.time * sqNorm v := by
    nlinarith [sq_nonneg (det s v)]
  have hqpos : quadRoot (tauA v) (tauB p s v) (tauC p s v) 1 =
      (-(2 * dot s v + p.time * sqNorm v) + Real.sqrt d) / (2 * sqNorm v) := by
    change (-(2 * dot s v + p.time * sqNorm v) + 1 * Real.sqrt d) / (2 * sqNorm v) = _
    ring
  rw [hqpos]
  unfold horizontalTCA
  rw [div_le_iff₀ ha2, div_mul_eq_mul_div, le_div_iff₀ ha]
  nlinarith

/-- Unbounded decomposition of `horizontalWCVTau` as the union of the `tau ≤ TAU`
quadratic interval and the `DTHR` proximity interval, for `v ≠ 0`. -/
theorem horizontal_tau_unbounded (p : HorizontalThresholds) (s v : Vec2)
    (t : ℝ) (hv : v ≠ 0) :
    horizontalWCVTau p (s + t • v) v ↔
      0 ≤ horizontalDelta p s v ∧
        ((thetaD p s v (-1) ≤ t ∧ t ≤ thetaD p s v 1) ∨
          (0 ≤ discr (tauA v) (tauB p s v) (tauC p s v) ∧
            quadRoot (tauA v) (tauB p s v) (tauC p s v) (-1) ≤ t ∧
            t ≤ quadRoot (tauA v) (tauB p s v) (tauC p s v) 1)) := by
  have ha_pos : 0 < tauA v := sqNorm_pos hv
  rw [horizontal_WCV_tau_rew, horizontal_proximity_iff p s v t hv,
    closest_point_advance s v t hv, ← horizontalDelta_nonneg_iff p s v hv]
  constructor
  · rintro (⟨hd, hlo, hhi⟩ | ⟨hdt, hd, htau⟩)
    · exact ⟨hd, Or.inl ⟨hlo, hhi⟩⟩
    · unfold tau at htau
      rw [div_le_iff_of_neg hdt] at htau
      have hq : tauA v * t ^ 2 + tauB p s v * t + tauC p s v ≤ 0 := by
        rw [tau_quad_eval]
        linarith
      exact ⟨hd, Or.inr ((quad_le_zero_iff ha_pos).mp hq)⟩
  · rintro ⟨hd, ⟨hlo, hhi⟩ | ⟨hdiscr, hlo, hhi⟩⟩
    · exact Or.inl ⟨hd, hlo, hhi⟩
    · have hq := (quad_le_zero_iff ha_pos).mpr ⟨hdiscr, hlo, hhi⟩
      rw [tau_quad_eval] at hq
      by_cases hdt : dot (s + t • v) v < 0
      · have htau : tau (s + t • v) v ≤ p.time := by
          unfold tau
          rw [div_le_iff_of_neg hdt]
          linarith
        exact Or.inr ⟨hdt, hd, htau⟩
      · have hdt_nn : 0 ≤ dot (s + t • v) v := le_of_not_gt hdt
        have hmul : 0 ≤ p.time * dot (s + t • v) v := mul_nonneg p.time_nonneg hdt_nn
        have hsq0 : sqNorm (s + t • v) ≤ p.distance ^ 2 := by
          nlinarith [sqNorm_nonneg (s + t • v), sq_nonneg p.distance]
        exact Or.inl ((horizontal_proximity_iff p s v t hv).mp hsq0)

theorem horizontalWCVTau_zero_velocity (p : HorizontalThresholds) (s : Vec2) :
    horizontalWCVTau p s 0 ↔ sqNorm s ≤ p.distance ^ 2 := by
  rw [horizontal_WCV_tau_rew]
  simp

theorem horizontal_tau_no_future_nonneg_dot (p : HorizontalThresholds) (s v : Vec2)
    (t : ℝ) (ht : 0 ≤ t) (hout : ¬ sqNorm s ≤ p.distance ^ 2) (hb : 0 ≤ dot s v) :
    ¬ horizontalWCVTau p (s + t • v) v := by
  rw [horizontal_WCV_tau_rew]
  have hgrowth := mul_nonneg (by linarith : 0 ≤ 2 * t) hb
  have hquad := mul_nonneg (sq_nonneg t) (sqNorm_nonneg v)
  have hdot := mul_nonneg ht (sqNorm_nonneg v)
  rintro (h | h)
  · rw [sqNorm_advance] at h
    linarith
  · rw [dot_advance] at h
    linarith [h.1]

/-- Literal endpoint translation of PVS `horizontal_WCV_tau_interval`. -/
noncomputable def horizontalTauRawInterval (p : HorizontalThresholds) (T : ℝ)
    (s v : Vec2) : ℝ × ℝ :=
  let a := tauA v
  let b := tauB p s v
  let c := tauC p s v
  if a = 0 ∧ sqNorm s ≤ p.distance ^ 2 then (0, T)
  else if sqNorm s ≤ p.distance ^ 2 then (0, min T (thetaD p s v 1))
  else if 0 ≤ dot s v ∨ horizontalDelta p s v < 0 then (T, 0)
  else
    let tauin := if 0 ≤ discr a b c then max 0 (quadRoot a b c (-1)) else T
    let tauout := if 0 ≤ discr a b c then min T (quadRoot a b c 1) else 0
    let Din := max 0 (thetaD p s v (-1))
    let Dout := min T (thetaD p s v 1)
    if tauout < tauin ∧ Dout < Din then (T, 0)
    else if tauout < tauin then (Din, Dout)
    else if Dout < Din then (tauin, tauout)
    else (min tauin Din, Dout)

theorem horizontal_tau_raw_bounds (p : HorizontalThresholds) (T : ℝ) (hT : 0 < T)
    (s v : Vec2) :
    (0 ≤ (horizontalTauRawInterval p T s v).1 ∧
      (horizontalTauRawInterval p T s v).1 ≤ T) ∧
    (0 ≤ (horizontalTauRawInterval p T s v).2 ∧
      (horizontalTauRawInterval p T s v).2 ≤ T) := by
  classical
  by_cases hv : v = 0
  · subst v
    by_cases hs : sqNorm s ≤ p.distance ^ 2
    · simp [horizontalTauRawInterval, tauA, hs, hT.le]
    · simp [horizontalTauRawInterval, tauA, hs, hT.le]
  · have ha_ne : tauA v ≠ 0 := ne_of_gt (sqNorm_pos hv)
    unfold horizontalTauRawInterval
    dsimp only
    rw [ite_eq_right (fun h => ha_ne h.1)]
    by_cases hs : sqNorm s ≤ p.distance ^ 2
    · rw [ite_eq_left hs]
      have hzero := (horizontal_proximity_iff p s v 0 hv).mp (by simpa using hs)
      exact ⟨⟨le_rfl, hT.le⟩, ⟨le_min hT.le hzero.2.2, min_le_left _ _⟩⟩
    · rw [ite_eq_right hs]
      by_cases hbad : 0 ≤ dot s v ∨ horizontalDelta p s v < 0
      · rw [ite_eq_left hbad]
        exact ⟨⟨hT.le, le_rfl⟩, ⟨le_rfl, hT.le⟩⟩
      · rw [ite_eq_right hbad]
        have hdot : dot s v < 0 := lt_of_not_ge (not_or.mp hbad).1
        have hk : 0 < horizontalTCA s v := by
          rw [← tcpa_eq_horizontalTCA]
          exact tcpa_pos_of_converging hdot
        have htheta1_pos : 0 < thetaD p s v 1 :=
          lt_of_lt_of_le hk (thetaD_brackets_tca p s v hv).2
        set tauin := if 0 ≤ discr (tauA v) (tauB p s v) (tauC p s v) then
          max 0 (quadRoot (tauA v) (tauB p s v) (tauC p s v) (-1)) else T
        set tauout := if 0 ≤ discr (tauA v) (tauB p s v) (tauC p s v) then
          min T (quadRoot (tauA v) (tauB p s v) (tauC p s v) 1) else 0
        set Din := max 0 (thetaD p s v (-1))
        set Dout := min T (thetaD p s v 1)
        have htauin_nn : 0 ≤ tauin := by
          change 0 ≤ if 0 ≤ discr (tauA v) (tauB p s v) (tauC p s v) then
            max 0 (quadRoot (tauA v) (tauB p s v) (tauC p s v) (-1)) else T
          split_ifs
          · exact le_max_left _ _
          · exact hT.le
        have htauout_leT : tauout ≤ T := by
          change (if 0 ≤ discr (tauA v) (tauB p s v) (tauC p s v) then
            min T (quadRoot (tauA v) (tauB p s v) (tauC p s v) 1) else 0) ≤ T
          split_ifs
          · exact min_le_left _ _
          · exact hT.le
        have hDin_nn : 0 ≤ Din := le_max_left _ _
        have hDout_nn : 0 ≤ Dout := le_min hT.le htheta1_pos.le
        have hDout_leT : Dout ≤ T := min_le_left _ _
        by_cases h1 : tauout < tauin ∧ Dout < Din
        · rw [ite_eq_left h1]
          exact ⟨⟨hT.le, le_rfl⟩, ⟨le_rfl, hT.le⟩⟩
        · rw [ite_eq_right h1]
          by_cases h2 : tauout < tauin
          · rw [ite_eq_left h2]
            have hD_ok : Din ≤ Dout := le_of_not_gt (fun h => h1 ⟨h2, h⟩)
            exact ⟨⟨hDin_nn, le_trans hD_ok hDout_leT⟩, ⟨hDout_nn, hDout_leT⟩⟩
          · rw [ite_eq_right h2]
            have htau_ok : tauin ≤ tauout := le_of_not_gt h2
            by_cases h3 : Dout < Din
            · rw [ite_eq_left h3]
              exact ⟨⟨htauin_nn, le_trans htau_ok htauout_leT⟩,
                ⟨le_trans htauin_nn htau_ok, htauout_leT⟩⟩
            · rw [ite_eq_right h3]
              have hD_ok : Din ≤ Dout := le_of_not_gt h3
              exact ⟨⟨le_min htauin_nn hDin_nn,
                le_trans (min_le_right _ _) (le_trans hD_ok hDout_leT)⟩,
                ⟨hDout_nn, hDout_leT⟩⟩

/-- Typed translation of PVS `horizontal_WCV_tau_interval`. -/
noncomputable def horizontalTauInterval (p : HorizontalThresholds) (T : PositiveHorizon)
    (s v : Vec2) : EntryExit (Lookahead.fromZero T) :=
  let r := horizontalTauRawInterval p T.val s v
  let hb := horizontal_tau_raw_bounds p T.val T.property s v
  ⟨r.1, r.2, hb.1, hb.2⟩

/-- Port of PVS `horizontal_WCV_tau_interval_sound`. -/
theorem horizontal_WCV_tau_interval_sound (p : HorizontalThresholds) :
    horizontalIntervalSound p safeTauTimeVariable (horizontalTauInterval p) := by
  classical
  intro T s v
  have hT : 0 < T.val := T.property
  have hempty_nn : ¬ (T.val ≤ (0 : ℝ)) := not_le.mpr hT
  by_cases hv : v = 0
  · subst v
    by_cases hs : sqNorm s ≤ p.distance ^ 2
    · have hentry : (horizontalTauInterval p T s 0).entry = 0 := by
        simp [horizontalTauInterval, horizontalTauRawInterval, tauA, hs]
      have hexit : (horizontalTauInterval p T s 0).exit = T.val := by
        simp [horizontalTauInterval, horizontalTauRawInterval, tauA, hs]
      constructor
      · intro _ t ht
        rw [hentry, hexit]
        exact ⟨fun hout => by rcases hout with h | h <;> linarith [ht.1, ht.2],
          fun _ => by change horizontalWCVTau p (s + t • 0) 0; simpa [horizontalWCVTau_zero_velocity] using hs⟩
      · intro _
        change (horizontalTauInterval p T s 0).entry ≤ (horizontalTauInterval p T s 0).exit
        rw [hentry, hexit]
        exact hT.le
    · have hentry : (horizontalTauInterval p T s 0).entry = T.val := by
        simp [horizontalTauInterval, horizontalTauRawInterval, tauA, hs]
      have hexit : (horizontalTauInterval p T s 0).exit = 0 := by
        simp [horizontalTauInterval, horizontalTauRawInterval, tauA, hs]
      constructor
      · intro hn
        change (horizontalTauInterval p T s 0).entry ≤ (horizontalTauInterval p T s 0).exit at hn
        rw [hentry, hexit] at hn
        exact False.elim (hempty_nn hn)
      · rintro ⟨t, _, hw⟩
        change horizontalWCVTau p (s + t • 0) 0 at hw
        simp [horizontalWCVTau_zero_velocity] at hw
        exact False.elim (hs hw)
  · have ha_ne : tauA v ≠ 0 := ne_of_gt (sqNorm_pos hv)
    by_cases hs : sqNorm s ≤ p.distance ^ 2
    · have hzero := (horizontal_proximity_iff p s v 0 hv).mp (by simpa using hs)
      have hentry : (horizontalTauInterval p T s v).entry = 0 := by
        change (horizontalTauRawInterval p T.val s v).1 = 0
        unfold horizontalTauRawInterval; dsimp only
        rw [ite_eq_right (fun h => ha_ne h.1), ite_eq_left hs]
      have hexit : (horizontalTauInterval p T s v).exit = min T.val (thetaD p s v 1) := by
        change (horizontalTauRawInterval p T.val s v).2 = min T.val (thetaD p s v 1)
        unfold horizontalTauRawInterval; dsimp only
        rw [ite_eq_right (fun h => ha_ne h.1), ite_eq_left hs]
      have hmem : ∀ t, (0 ≤ t ∧ t ≤ T.val) →
          (horizontalWCVTau p (s + t • v) v ↔ 0 ≤ t ∧ t ≤ min T.val (thetaD p s v 1)) := by
        intro t ht
        rw [horizontal_tau_unbounded p s v t hv, le_min_iff]
        constructor
        · rintro ⟨_, ⟨_, hhi⟩ | ⟨hdiscr, _, hhi⟩⟩
          · exact ⟨ht.1, ht.2, hhi⟩
          · have hhi' := le_trans hhi (le_trans (tau_upper_root_le_tca p s v hv hdiscr)
              (thetaD_brackets_tca p s v hv).2)
            exact ⟨ht.1, ht.2, hhi'⟩
        · rintro ⟨_, _, hhi⟩
          exact ⟨hzero.1, Or.inl ⟨le_trans hzero.2.1 ht.1, hhi⟩⟩
      constructor
      · intro _ t ht
        rw [hentry, hexit]
        constructor
        · intro hout hw
          have hm := (hmem t ht).mp hw
          rcases hout with hout | hout <;> linarith [hm.1, hm.2]
        · intro hedge
          apply (hmem t ht).mpr
          rcases hedge with rfl | rfl
          · exact ⟨le_rfl, le_min hT.le hzero.2.2⟩
          · exact ⟨le_min hT.le hzero.2.2, le_rfl⟩
      · intro _
        change (horizontalTauInterval p T s v).entry ≤ (horizontalTauInterval p T s v).exit
        rw [hentry, hexit]
        exact le_min hT.le hzero.2.2
    · by_cases hbad : 0 ≤ dot s v ∨ horizontalDelta p s v < 0
      · have hentry : (horizontalTauInterval p T s v).entry = T.val := by
          change (horizontalTauRawInterval p T.val s v).1 = T.val
          unfold horizontalTauRawInterval; dsimp only
          rw [ite_eq_right (fun h => ha_ne h.1), ite_eq_right hs, ite_eq_left hbad]
        have hexit : (horizontalTauInterval p T s v).exit = 0 := by
          change (horizontalTauRawInterval p T.val s v).2 = 0
          unfold horizontalTauRawInterval; dsimp only
          rw [ite_eq_right (fun h => ha_ne h.1), ite_eq_right hs, ite_eq_left hbad]
        constructor
        · intro hn
          change (horizontalTauInterval p T s v).entry ≤ (horizontalTauInterval p T s v).exit at hn
          rw [hentry, hexit] at hn
          exact False.elim (hempty_nn hn)
        · rintro ⟨t, ht, hw⟩
          change horizontalWCVTau p (s + t • v) v at hw
          rcases hbad with hb | hd
          · exact False.elim (horizontal_tau_no_future_nonneg_dot p s v t ht.1 hs hb hw)
          · have hd' := ((horizontal_tau_unbounded p s v t hv).mp hw).1
            linarith
      · have hdot : dot s v < 0 := lt_of_not_ge (not_or.mp hbad).1
        have hd : 0 ≤ horizontalDelta p s v := le_of_not_gt (not_or.mp hbad).2
        set tauin := if 0 ≤ discr (tauA v) (tauB p s v) (tauC p s v) then
          max 0 (quadRoot (tauA v) (tauB p s v) (tauC p s v) (-1)) else T.val
        set tauout := if 0 ≤ discr (tauA v) (tauB p s v) (tauC p s v) then
          min T.val (quadRoot (tauA v) (tauB p s v) (tauC p s v) 1) else 0
        set Din := max 0 (thetaD p s v (-1))
        set Dout := min T.val (thetaD p s v 1)
        have hraw : horizontalTauRawInterval p T.val s v =
            if tauout < tauin ∧ Dout < Din then (T.val, 0)
            else if tauout < tauin then (Din, Dout)
            else if Dout < Din then (tauin, tauout)
            else (min tauin Din, Dout) := by
          unfold horizontalTauRawInterval; dsimp only
          rw [ite_eq_right (fun h => ha_ne h.1), ite_eq_right hs, ite_eq_right hbad]
        -- Exact characterization of membership in the two sub-intervals over [0, T]
        have hD_iff : ∀ t, (0 ≤ t ∧ t ≤ T.val) →
            ((thetaD p s v (-1) ≤ t ∧ t ≤ thetaD p s v 1) ↔ Din ≤ t ∧ t ≤ Dout) := by
          intro t ht
          simp only [Din, Dout, max_le_iff, le_min_iff]
          constructor
          · rintro ⟨hlo, hhi⟩; exact ⟨⟨ht.1, hlo⟩, ht.2, hhi⟩
          · rintro ⟨⟨_, hlo⟩, _, hhi⟩; exact ⟨hlo, hhi⟩
        have htau_iff : ∀ t, (0 ≤ t ∧ t ≤ T.val) →
            ((0 ≤ discr (tauA v) (tauB p s v) (tauC p s v) ∧
              quadRoot (tauA v) (tauB p s v) (tauC p s v) (-1) ≤ t ∧
              t ≤ quadRoot (tauA v) (tauB p s v) (tauC p s v) 1) ↔
              tauin ≤ t ∧ t ≤ tauout) := by
          intro t ht
          by_cases hdiscr : 0 ≤ discr (tauA v) (tauB p s v) (tauC p s v)
          · have hti : tauin = max 0 (quadRoot (tauA v) (tauB p s v) (tauC p s v) (-1)) :=
              ite_eq_left hdiscr
            have hto : tauout = min T.val (quadRoot (tauA v) (tauB p s v) (tauC p s v) 1) :=
              ite_eq_left hdiscr
            rw [hti, hto, max_le_iff, le_min_iff]
            constructor
            · rintro ⟨_, hlo, hhi⟩; exact ⟨⟨ht.1, hlo⟩, ht.2, hhi⟩
            · rintro ⟨⟨_, hlo⟩, _, hhi⟩; exact ⟨hdiscr, hlo, hhi⟩
          · have hti : tauin = T.val := ite_eq_right hdiscr
            have hto : tauout = 0 := ite_eq_right hdiscr
            rw [hti, hto]
            constructor
            · rintro ⟨hd', _, _⟩; exact False.elim (hdiscr hd')
            · rintro ⟨h1, h2⟩; linarith
        have hw_iff : ∀ t, (0 ≤ t ∧ t ≤ T.val) →
            (horizontalWCVTau p (s + t • v) v ↔
              (Din ≤ t ∧ t ≤ Dout) ∨ (tauin ≤ t ∧ t ≤ tauout)) := by
          intro t ht
          rw [horizontal_tau_unbounded p s v t hv, hD_iff t ht, htau_iff t ht]
          exact and_iff_right hd
        have htauout_le_Dout : tauout ≤ Dout := by
          by_cases hdiscr : 0 ≤ discr (tauA v) (tauB p s v) (tauC p s v)
          · have hto : tauout = min T.val (quadRoot (tauA v) (tauB p s v) (tauC p s v) 1) :=
              ite_eq_left hdiscr
            rw [hto]
            have hle := le_trans (tau_upper_root_le_tca p s v hv hdiscr)
              (thetaD_brackets_tca p s v hv).2
            exact le_min (min_le_left _ _) (le_trans (min_le_right _ _) hle)
          · have hto : tauout = 0 := ite_eq_right hdiscr
            rw [hto]
            have hk : 0 < horizontalTCA s v := by
              rw [← tcpa_eq_horizontalTCA]
              exact tcpa_pos_of_converging hdot
            exact le_min hT.le (le_trans hk.le (thetaD_brackets_tca p s v hv).2)
        -- Split on the 4 output branches of horizontalTauRawInterval
        by_cases h1 : tauout < tauin ∧ Dout < Din
        · have hentry : (horizontalTauInterval p T s v).entry = T.val := by
            change (horizontalTauRawInterval p T.val s v).1 = T.val
            rw [hraw, ite_eq_left h1]
          have hexit : (horizontalTauInterval p T s v).exit = 0 := by
            change (horizontalTauRawInterval p T.val s v).2 = 0
            rw [hraw, ite_eq_left h1]
          constructor
          · intro hn
            change (horizontalTauInterval p T s v).entry ≤ (horizontalTauInterval p T s v).exit at hn
            rw [hentry, hexit] at hn
            exact False.elim (hempty_nn hn)
          · rintro ⟨t, ht, hw⟩
            have hmem := (hw_iff t ht).mp hw
            rcases hmem with ⟨a, b⟩ | ⟨a, b⟩ <;> linarith [h1.1, h1.2]
        · by_cases h2 : tauout < tauin
          · have hD_ok : Din ≤ Dout := le_of_not_gt (fun h => h1 ⟨h2, h⟩)
            have hentry : (horizontalTauInterval p T s v).entry = Din := by
              change (horizontalTauRawInterval p T.val s v).1 = Din
              rw [hraw, ite_eq_right h1, ite_eq_left h2]
            have hexit : (horizontalTauInterval p T s v).exit = Dout := by
              change (horizontalTauRawInterval p T.val s v).2 = Dout
              rw [hraw, ite_eq_right h1, ite_eq_left h2]
            constructor
            · intro _ t ht
              rw [hentry, hexit]
              constructor
              · intro hout hw
                rcases (hw_iff t ht).mp hw with ⟨a, b⟩ | ⟨a, b⟩
                · rcases hout with hout | hout <;> linarith
                · linarith
              · intro hedge
                apply (hw_iff t ht).mpr
                rcases hedge with rfl | rfl
                · exact Or.inl ⟨le_rfl, hD_ok⟩
                · exact Or.inl ⟨hD_ok, le_rfl⟩
            · intro _
              change (horizontalTauInterval p T s v).entry ≤ (horizontalTauInterval p T s v).exit
              rw [hentry, hexit]
              exact hD_ok
          · have htau_ok : tauin ≤ tauout := le_of_not_gt h2
            by_cases h3 : Dout < Din
            · have hentry : (horizontalTauInterval p T s v).entry = tauin := by
                change (horizontalTauRawInterval p T.val s v).1 = tauin
                rw [hraw, ite_eq_right h1, ite_eq_right h2, ite_eq_left h3]
              have hexit : (horizontalTauInterval p T s v).exit = tauout := by
                change (horizontalTauRawInterval p T.val s v).2 = tauout
                rw [hraw, ite_eq_right h1, ite_eq_right h2, ite_eq_left h3]
              constructor
              · intro _ t ht
                rw [hentry, hexit]
                constructor
                · intro hout hw
                  rcases (hw_iff t ht).mp hw with ⟨a, b⟩ | ⟨a, b⟩
                  · linarith
                  · rcases hout with hout | hout <;> linarith
                · intro hedge
                  apply (hw_iff t ht).mpr
                  rcases hedge with rfl | rfl
                  · exact Or.inr ⟨le_rfl, htau_ok⟩
                  · exact Or.inr ⟨htau_ok, le_rfl⟩
              · intro _
                change (horizontalTauInterval p T s v).entry ≤ (horizontalTauInterval p T s v).exit
                rw [hentry, hexit]
                exact htau_ok
            · have hD_ok : Din ≤ Dout := le_of_not_gt h3
              have hentry : (horizontalTauInterval p T s v).entry = min tauin Din := by
                change (horizontalTauRawInterval p T.val s v).1 = min tauin Din
                rw [hraw, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]
              have hexit : (horizontalTauInterval p T s v).exit = Dout := by
                change (horizontalTauRawInterval p T.val s v).2 = Dout
                rw [hraw, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]
              constructor
              · intro _ t ht
                rw [hentry, hexit]
                constructor
                · intro hout hw
                  rcases (hw_iff t ht).mp hw with ⟨a, b⟩ | ⟨a, b⟩
                  · rcases hout with hout | hout
                    · linarith [min_le_right tauin Din]
                    · linarith
                  · rcases hout with hout | hout
                    · linarith [min_le_left tauin Din]
                    · linarith [htauout_le_Dout]
                · intro hedge
                  apply (hw_iff t ht).mpr
                  rcases hedge with rfl | rfl
                  · rcases min_cases tauin Din with ⟨hmin, _⟩ | ⟨hmin, _⟩
                    · rw [hmin]; exact Or.inr ⟨le_rfl, htau_ok⟩
                    · rw [hmin]; exact Or.inl ⟨le_rfl, hD_ok⟩
                  · exact Or.inl ⟨hD_ok, le_rfl⟩
              · intro _
                change (horizontalTauInterval p T s v).entry ≤ (horizontalTauInterval p T s v).exit
                rw [hentry, hexit]
                exact le_trans (min_le_right _ _) hD_ok

end Daidalus

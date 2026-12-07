module

public import Daidalus.Alerting

@[expose] public section

/-!
# Strict (positive-duration) threshold alerting

NASA's PVS alertor `PVS/DAIDALUS/alerting.pvs` `alertor_from_conf` alerts only when the
conflict interval returned by the detector over `[0, alerting_time]` has strictly positive
duration (`ent_ex`2 - ent_ex`1 > 0`). The detector for a threshold alert level is
`wcv_taumod_cd` (`PVS/DAIDALUS/los_and_cd.pvs`), which on a window `B < T` returns the entry and
exit of `WCV_taumod_interval`.

`Daidalus.threshAlert` (in `Daidalus.Alerting`) instead alerts whenever the interval is
nonempty (`entry ≤ exit`), hence also on single-instant (grazing) warnings. This module adds the
PVS-faithful predicate `threshAlertStrict` and the matching multi-level `alertLevelStrict`
under new names; the existing `threshAlert` and `alertLevel` are unchanged.
-/

namespace Daidalus

namespace EntryExit

/-- A bounded interval whose membership agrees with `pred` on the window has positive duration
iff `pred` holds at two distinct times of the window. -/
theorem entry_lt_exit_iff {w : Lookahead} (ee : EntryExit w) (pred : ℝ → Prop)
    (hc : ∀ t, (w.start ≤ t ∧ t ≤ w.finish) → (pred t ↔ ee.Mem t)) :
    ee.entry < ee.exit ↔
      ∃ t₁ t₂ : ℝ, w.start ≤ t₁ ∧ t₁ < t₂ ∧ t₂ ≤ w.finish ∧ pred t₁ ∧ pred t₂ := by
  constructor
  · intro h
    refine ⟨ee.entry, ee.exit, ee.entry_bounds.1, h, ee.exit_bounds.2, ?_, ?_⟩
    · exact (hc ee.entry ee.entry_bounds).mpr ⟨le_rfl, h.le⟩
    · exact (hc ee.exit ee.exit_bounds).mpr ⟨h.le, le_rfl⟩
  · rintro ⟨t₁, t₂, h₁, h₁₂, h₂, p₁, p₂⟩
    have m₁ := (hc t₁ ⟨h₁, by linarith⟩).mp p₁
    have m₂ := (hc t₂ ⟨by linarith, h₂⟩).mp p₂
    exact lt_of_le_of_lt m₁.1 (lt_of_lt_of_le h₁₂ m₂.2)

end EntryExit

/-- Strict threshold alert predicate for a single `AlertLevelConfig`: the `WCVTaumodInterval`
over `[0, alertingTime]` has strictly positive duration (`entry < exit`).

PVS (`PVS/DAIDALUS/alerting.pvs`):
```
alertor_from_conf(cd: ConfDetector, lookahead: nnreal)(aco)(aci): bool =
    LET ent_ex = cd(0,lookahead, aco, aci) IN ent_ex`2-ent_ex`1 > 0
thresh_alertor_from_table(at)(aco:{nza: Aircraft | sqv(vect2(nza`v)) > 0})(aci) =
    alertor_from_conf(WCV_from_table(at`wcv), at`alerting_time)(aco)(aci)
```
with `wcv_taumod_cd` returning `(entry, exit)` of `WCV_taumod_interval` on `[B, T]` when `B < T`.

Remaining differences from PVS: the relative state `(s, v)` is intruder minus ownship; the
PVS restriction to an ownship with nonzero horizontal ground speed is a domain restriction on the
aircraft that does not change this predicate on relative states; the Lean alerting time is
strictly positive, which loses no alerts since PVS at `alerting_time = 0` returns `(T, T)` or
`(-1, -2)` and so never alerts. -/
noncomputable def threshAlertStrict (cfg : AlertLevelConfig) (s v : Vec3) : Prop :=
  (WCVTaumodInterval cfg.thresholds (Lookahead.fromZero cfg.alertingTime) s v).entry <
    (WCVTaumodInterval cfg.thresholds (Lookahead.fromZero cfg.alertingTime) s v).exit

/-- Interval-free characterization of `threshAlertStrict`: the `WCVTaumod` warning holds at two
distinct times of `[0, alertingTime]` (by local convexity it then holds on all of the segment
between them). -/
theorem threshAlertStrict_iff_exists_two (cfg : AlertLevelConfig) (s v : Vec3) :
    threshAlertStrict cfg s v ↔
      ∃ t₁ t₂ : ℝ, 0 ≤ t₁ ∧ t₁ < t₂ ∧ t₂ ≤ cfg.alertingTime.val ∧
        WCVTaumod cfg.thresholds (s + t₁ • v) v ∧ WCVTaumod cfg.thresholds (s + t₂ • v) v :=
  EntryExit.entry_lt_exit_iff _ (fun t => WCVTaumod cfg.thresholds (s + t • v) v)
    (fun t ht => WCV_taumod_interval_correct cfg.thresholds (Lookahead.fromZero cfg.alertingTime)
      s v t ht)

/-- Strict alerting implies the (nonstrict) `threshAlert`. -/
theorem threshAlert_of_strict {cfg : AlertLevelConfig} {s v : Vec3}
    (h : threshAlertStrict cfg s v) : threshAlert cfg s v := by
  rw [threshAlertStrict_iff_exists_two] at h
  obtain ⟨t₁, _, h₀, _, h₂, w₁, _⟩ := h
  unfold threshAlert
  rw [WCV_taumod_detection_all_windows_correct]
  exact ⟨t₁, ⟨h₀, by linarith⟩, w₁⟩

/-- Monotonicity of strict alerting under nested alert volumes. -/
theorem threshAlertStrict_mono {a₁ a₂ : AlertLevelConfig} (hsub : a₁.SubVolume a₂) (s v : Vec3) :
    threshAlertStrict a₁ s v → threshAlertStrict a₂ s v := by
  rw [threshAlertStrict_iff_exists_two, threshAlertStrict_iff_exists_two]
  rintro ⟨t₁, t₂, h₀, h₁₂, h₂, w₁, w₂⟩
  exact ⟨t₁, t₂, h₀, h₁₂, le_trans h₂ hsub.2,
    WCV_taumod_mono a₁.thresholds a₂.thresholds hsub.1 _ v w₁,
    WCV_taumod_mono a₁.thresholds a₂.thresholds hsub.1 _ v w₂⟩

/-- A concrete DO-365 alert level used by the separating example. -/
noncomputable def strictExampleConfig : AlertLevelConfig :=
  ⟨do365EnRouteThresholds, ⟨60, by norm_num⟩⟩

theorem strictExample_warning_iff (t : ℝ) (ht : 0 ≤ t) :
    WCVTaumod strictExampleConfig.thresholds (((0, 0), -450) + t • ((0, 0), -1)) ((0, 0), -1) ↔
      t = 0 := by
  have hadd : (((0, 0), -450) + t • ((0, 0), -1) : Vec3) = ((0, 0), -450 - t) := by
    ext <;> simp [sub_eq_add_neg]
  have hh : horizontalWCVTaumod strictExampleConfig.thresholds.horizontal (0, 0) (0, 0) := by
    rw [Prod.mk_zero_zero, horizontalWCVTaumod_zero_velocity]
    simp [strictExampleConfig, do365EnRouteThresholds, sqNorm]
  rw [hadd]
  change horizontalWCVTaumod _ _ _ ∧ verticalWCV _ _ _ ↔ _
  simp only [hh, true_and]
  constructor
  · intro hv
    by_contra hne
    have htp : 0 < t := lt_of_le_of_ne ht (Ne.symm hne)
    rcases hv with h | ⟨h1, _⟩
    · simp only [strictExampleConfig, do365EnRouteThresholds] at h
      rw [abs_le] at h
      linarith [h.1]
    · have hc : ¬ t + 450 < 0 := by linarith
      simp [timeToCoaltitude, hc] at h1
      linarith
  · rintro rfl
    left
    simp [strictExampleConfig, do365EnRouteThresholds]

/-- The converse of `threshAlert_of_strict` fails: the intruder is co-located horizontally and
sits exactly on the vertical `ZTHR = 450 ft` boundary at `t = 0`, then descends away. The only
warning instant is `t = 0`, so `threshAlert` fires but `threshAlertStrict` does not. -/
theorem threshAlert_not_strict_example :
    threshAlert strictExampleConfig ((0, 0), -450) ((0, 0), -1) ∧
      ¬ threshAlertStrict strictExampleConfig ((0, 0), -450) ((0, 0), -1) := by
  constructor
  · unfold threshAlert
    rw [WCV_taumod_detection_all_windows_correct]
    refine ⟨0, ⟨le_rfl, by norm_num [strictExampleConfig]⟩, ?_⟩
    exact (strictExample_warning_iff 0 le_rfl).mpr rfl
  · rw [threshAlertStrict_iff_exists_two]
    rintro ⟨t₁, t₂, h₀, h₁₂, _, w₁, w₂⟩
    have e₁ := (strictExample_warning_iff t₁ h₀).mp w₁
    have e₂ := (strictExample_warning_iff t₂ (by linarith)).mp w₂
    linarith

/-- Multi-level strict alert severity index over levels listed in decreasing severity
(highest-severity level first), the recursion of PVS `alert_from_at_list`:
```
IF null?(at_list) THEN 0
ELSIF alertor(par, ucore, car(at_list))(aco)(aci) THEN length(at_list)
ELSE alert_from_at_list(par, ucore, cdr(at_list))(aco)(aci) ENDIF
```
with the strict `threshAlertStrict` as the per-level alertor. -/
noncomputable def alertLevelStrictRev : List AlertLevelConfig → Vec3 → Vec3 → Nat
  | [], _, _ => 0
  | cfg :: rest, s, v => by
      classical
      exact if threshAlertStrict cfg s v then rest.length + 1 else alertLevelStrictRev rest s v

/-- Strict analogue of `alertLevel`: levels are given from lowest severity (index 1) to highest
(index `n`), and PVS `alerting` applies `alert_from_at_list` to `reverse(par`alertor`2)`. -/
noncomputable def alertLevelStrict (levels : List AlertLevelConfig) (s v : Vec3) : Nat :=
  alertLevelStrictRev levels.reverse s v

theorem alertLevelStrictRev_le_length (levels : List AlertLevelConfig) (s v : Vec3) :
    alertLevelStrictRev levels s v ≤ levels.length := by
  induction levels with
  | nil => simp [alertLevelStrictRev]
  | cons cfg rest ih =>
      classical
      unfold alertLevelStrictRev
      split_ifs
      · exact le_rfl
      · exact le_trans ih (Nat.le_succ _)

theorem alertLevelStrict_le_length (levels : List AlertLevelConfig) (s v : Vec3) :
    alertLevelStrict levels s v ≤ levels.length := by
  simpa [alertLevelStrict, List.length_reverse] using
    alertLevelStrictRev_le_length levels.reverse s v

theorem alertLevelStrictRev_eq_zero_iff (levels : List AlertLevelConfig) (s v : Vec3) :
    alertLevelStrictRev levels s v = 0 ↔ ∀ cfg ∈ levels, ¬ threshAlertStrict cfg s v := by
  induction levels with
  | nil => simp [alertLevelStrictRev]
  | cons cfg rest ih =>
      classical
      unfold alertLevelStrictRev
      by_cases h : threshAlertStrict cfg s v
      · rw [ite_eq_left h]
        constructor
        · intro hz; exact absurd hz (Nat.succ_ne_zero _)
        · intro hall; exact False.elim (hall cfg List.mem_cons_self h)
      · rw [ite_eq_right h, ih]
        constructor
        · intro hrest x hx
          rcases List.mem_cons.mp hx with rfl | hmem
          · exact h
          · exact hrest x hmem
        · intro hall x hx
          exact hall x (List.mem_cons_of_mem cfg hx)

/-- Exact zero-alert characterization: `alertLevelStrict = 0` iff no level alerts strictly. -/
theorem alertLevelStrict_eq_zero_iff (levels : List AlertLevelConfig) (s v : Vec3) :
    alertLevelStrict levels s v = 0 ↔ ∀ cfg ∈ levels, ¬ threshAlertStrict cfg s v := by
  rw [alertLevelStrict, alertLevelStrictRev_eq_zero_iff]
  simp only [List.mem_reverse]

/-- The strict level never exceeds the nonstrict `alertLevelRev`. -/
theorem alertLevelStrictRev_le_alertLevelRev (levels : List AlertLevelConfig) (s v : Vec3) :
    alertLevelStrictRev levels s v ≤ alertLevelRev levels s v := by
  induction levels with
  | nil => simp [alertLevelStrictRev, alertLevelRev]
  | cons cfg rest ih =>
      classical
      unfold alertLevelStrictRev alertLevelRev
      by_cases hs : threshAlertStrict cfg s v
      · have ha : threshAlert cfg s v := threshAlert_of_strict hs
        rw [ite_eq_left hs, ite_eq_left ha]
      · rw [ite_eq_right hs]
        by_cases ha : threshAlert cfg s v
        · rw [ite_eq_left ha]
          exact le_trans (alertLevelStrictRev_le_length rest s v) (Nat.le_succ _)
        · rw [ite_eq_right ha]
          exact ih

/-- The strict alert level never exceeds the nonstrict `alertLevel`. -/
theorem alertLevelStrict_le_alertLevel (levels : List AlertLevelConfig) (s v : Vec3) :
    alertLevelStrict levels s v ≤ alertLevel levels s v :=
  alertLevelStrictRev_le_alertLevelRev levels.reverse s v

/-- Strict analogue of `alertLevel_three_tier_spec` (Level 1 = Preventive, Level 2 = Corrective,
Level 3 = Warning, with `warning ⊆ corrective ⊆ preventive`). -/
theorem alertLevelStrict_three_tier_spec (preventive corrective warning : AlertLevelConfig)
    (hwc : warning.SubVolume corrective) (hcp : corrective.SubVolume preventive)
    (s v : Vec3) :
    let lvl := alertLevelStrict [preventive, corrective, warning] s v
    (lvl = 3 ↔ threshAlertStrict warning s v) ∧
    (2 ≤ lvl ↔ threshAlertStrict corrective s v) ∧
    (1 ≤ lvl ↔ threshAlertStrict preventive s v) := by
  classical
  have hrev : [preventive, corrective, warning].reverse = [warning, corrective, preventive] := rfl
  simp only [alertLevelStrict, hrev, alertLevelStrictRev, List.length_cons, List.length_nil]
  by_cases hw : threshAlertStrict warning s v
  · have hc : threshAlertStrict corrective s v := threshAlertStrict_mono hwc s v hw
    have hp : threshAlertStrict preventive s v := threshAlertStrict_mono hcp s v hc
    simp [hw, hc, hp]
  · simp only [ite_eq_right hw]
    by_cases hc : threshAlertStrict corrective s v
    · have hp : threshAlertStrict preventive s v := threshAlertStrict_mono hcp s v hc
      simp [hw, hc, hp]
    · simp only [ite_eq_right hc]
      by_cases hp : threshAlertStrict preventive s v
      · simp [hw, hc, hp]
      · simp [hw, hc, hp]

end Daidalus

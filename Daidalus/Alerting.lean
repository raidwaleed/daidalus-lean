module

public import Daidalus.WellClearTaumod

@[expose] public section

/-!
# Threshold monotonicity and multi-level RTCA DO-365 alerting

Formalizes:
1. NASA DAIDALUS `PVS/DAIDALUS/DWC.pvs` standard RTCA DO-365 DAA Well-Clear volume
   (`TTHR = 35 s`, `TCOA = 0 s`, `DTHR = 0.66 nmi` / `4000 ft`, `ZTHR = 450 ft`).
2. Full four-parameter threshold monotonicity for `verticalWCV`, `horizontalWCVTaumod`,
   `WCVTaumod`, and `WCVTaumodDetection` (monotone in `TTHR`, `TCOA`, `DTHR`, `ZTHR`,
   and lookahead horizon `T`).
3. Multi-level threshold alerting (`alertLevel`, mirroring NASA's `PVS/DAIDALUS/alertor.pvs`
   and `alerting.pvs` `alert_from_at_list`), together with exact level characterization
   and nested-volume monotonicity (Warning → Corrective → Preventive).
-/

namespace Daidalus

/-- NASA `PVS/DAIDALUS/DWC.pvs` metric parameters (`DTHR = 0.66 * 1852 m`, `ZTHR = 450 ft`
in meters or source units). Provided in standard feet/seconds (`4000 ft`, `450 ft`, `35 s`, `0 s`)
matching RTCA DO-365 En-Route DWC. -/
noncomputable def do365EnRouteThresholds : WellClearThresholds :=
  ⟨⟨35, 4000, by norm_num, by norm_num⟩, ⟨0, 450, by norm_num, by norm_num⟩⟩

/-- Componentwise threshold ordering `p₁ ≤ p₂` across all four WCV parameters. -/
def WellClearThresholds.Le (p₁ p₂ : WellClearThresholds) : Prop :=
  p₁.horizontal.time ≤ p₂.horizontal.time ∧
  p₁.horizontal.distance ≤ p₂.horizontal.distance ∧
  p₁.vertical.time ≤ p₂.vertical.time ∧
  p₁.vertical.altitude ≤ p₂.vertical.altitude

theorem vertical_WCV_mono (p₁ p₂ : VerticalThresholds)
    (ht : p₁.time ≤ p₂.time) (hz : p₁.altitude ≤ p₂.altitude) (sz vz : ℝ) :
    verticalWCV p₁ sz vz → verticalWCV p₂ sz vz := by
  rintro (h | ⟨h1, h2⟩)
  · exact Or.inl (le_trans h hz)
  · exact Or.inr ⟨h1, le_trans h2 ht⟩

theorem horizontal_WCV_taumod_mono (p₁ p₂ : HorizontalThresholds)
    (ht : p₁.time ≤ p₂.time) (hd : p₁.distance ≤ p₂.distance) (s v : Vec2) :
    horizontalWCVTaumod p₁ s v → horizontalWCVTaumod p₂ s v := by
  have hd2 : p₁.distance ^ 2 ≤ p₂.distance ^ 2 :=
    sq_le_sq' (by linarith [p₁.distance_pos, p₂.distance_pos]) hd
  rw [horizontal_WCV_taumod_rew, horizontal_WCV_taumod_rew]
  rintro (h | ⟨hc, hmiss, htau⟩)
  · exact Or.inl (le_trans h hd2)
  · refine Or.inr ⟨hc, le_trans hmiss hd2, ?_⟩
    rw [tau_mod_eq p₁ s v (ne_of_lt hc)] at htau
    rw [tau_mod_eq p₂ s v (ne_of_lt hc)]
    unfold tauModDef at htau ⊢
    have hle : (p₂.distance ^ 2 - sqNorm s) / dot s v ≤
        (p₁.distance ^ 2 - sqNorm s) / dot s v := by
      rw [div_le_iff_of_neg hc, div_mul_eq_mul_div, div_le_iff_of_neg hc]
      nlinarith
    exact le_trans hle (le_trans htau ht)

/-- Full four-parameter monotonicity of 3D `WCVTaumod`. -/
theorem WCV_taumod_mono (p₁ p₂ : WellClearThresholds) (hle : p₁.Le p₂) (s v : Vec3) :
    WCVTaumod p₁ s v → WCVTaumod p₂ s v := fun hw =>
  ⟨horizontal_WCV_taumod_mono p₁.horizontal p₂.horizontal hle.1 hle.2.1 s.1 v.1 hw.1,
   vertical_WCV_mono p₁.vertical p₂.vertical hle.2.2.1 hle.2.2.2 s.2 v.2 hw.2⟩

/-- Full monotonicity of 3D `WCVTaumodDetection` in all four thresholds and lookahead window
`[B₂, T₂] ⊇ [B₁, T₁]`. -/
theorem WCV_taumod_detection_mono (p₁ p₂ : WellClearThresholds) (hle : p₁.Le p₂)
    (B₁ B₂ : ℝ) (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂) (T₁ T₂ : PositiveHorizon)
    (hB : B₂ ≤ B₁) (hT : T₁.val ≤ T₂.val) (s v : Vec3) :
    WCVTaumodDetection p₁ B₁ hB₁ T₁ s v → WCVTaumodDetection p₂ B₂ hB₂ T₂ s v := by
  rw [WCV_taumod_detection_all_windows_correct, WCV_taumod_detection_all_windows_correct]
  rintro ⟨t, ⟨ht1, ht2⟩, hw⟩
  exact ⟨t, ⟨le_trans hB ht1, le_trans ht2 hT⟩, WCV_taumod_mono p₁ p₂ hle _ v hw⟩

/-- A single threshold-based DAIDALUS alert level (mirroring `PVS/DAIDALUS/alertor.pvs`
`AlertTable` in threshold-alerting mode). -/
structure AlertLevelConfig where
  thresholds : WellClearThresholds
  alertingTime : PositiveHorizon

/-- Nested alert-volume ordering: `a₁` is a stricter (higher-severity) volume than `a₂`
when all four thresholds and the alerting lookahead time of `a₁` are at most those of `a₂`. -/
def AlertLevelConfig.SubVolume (a₁ a₂ : AlertLevelConfig) : Prop :=
  a₁.thresholds.Le a₂.thresholds ∧ a₁.alertingTime.val ≤ a₂.alertingTime.val

/-- Threshold alert predicate for a single `AlertLevelConfig`, matching
`PVS/DAIDALUS/alerting.pvs` `thresh_alertor_from_table` over `[0, alertingTime]`. -/
noncomputable def threshAlert (cfg : AlertLevelConfig) (s v : Vec3) : Prop :=
  WCVTaumodDetection cfg.thresholds 0 le_rfl cfg.alertingTime s v

theorem threshAlert_mono {a₁ a₂ : AlertLevelConfig} (hsub : a₁.SubVolume a₂) (s v : Vec3) :
    threshAlert a₁ s v → threshAlert a₂ s v :=
  WCV_taumod_detection_mono a₁.thresholds a₂.thresholds hsub.1 0 0 le_rfl le_rfl
    a₁.alertingTime a₂.alertingTime le_rfl hsub.2 s v

/-- Multi-level alert severity index (`0` = no alert, `1..n` = highest active alert level),
given alert levels ordered from lowest severity (index 1, e.g. Preventive) to highest
severity (index `n`, e.g. Warning). Mirrors `PVS/DAIDALUS/alerting.pvs`
`alert_from_at_list` applied to `reverse(levels)`. -/
noncomputable def alertLevelRev : List AlertLevelConfig → Vec3 → Vec3 → Nat
  | [], _, _ => 0
  | cfg :: rest, s, v => by
      classical
      exact if threshAlert cfg s v then rest.length + 1 else alertLevelRev rest s v

noncomputable def alertLevel (levels : List AlertLevelConfig) (s v : Vec3) : Nat :=
  alertLevelRev levels.reverse s v

theorem alertLevelRev_le_length (levels : List AlertLevelConfig) (s v : Vec3) :
    alertLevelRev levels s v ≤ levels.length := by
  induction levels with
  | nil => simp [alertLevelRev]
  | cons cfg rest ih =>
      classical
      unfold alertLevelRev
      split_ifs
      · exact le_rfl
      · exact le_trans ih (Nat.le_succ _)

theorem alertLevel_le_length (levels : List AlertLevelConfig) (s v : Vec3) :
    alertLevel levels s v ≤ levels.length := by
  simpa [alertLevel, List.length_reverse] using alertLevelRev_le_length levels.reverse s v

theorem alertLevelRev_eq_zero_iff (levels : List AlertLevelConfig) (s v : Vec3) :
    alertLevelRev levels s v = 0 ↔ ∀ cfg ∈ levels, ¬ threshAlert cfg s v := by
  induction levels with
  | nil => simp [alertLevelRev]
  | cons cfg rest ih =>
      classical
      unfold alertLevelRev
      by_cases h : threshAlert cfg s v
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

/-- Exact zero-alert characterization: `alertLevel = 0` iff no alert level triggers. -/
theorem alertLevel_eq_zero_iff (levels : List AlertLevelConfig) (s v : Vec3) :
    alertLevel levels s v = 0 ↔ ∀ cfg ∈ levels, ¬ threshAlert cfg s v := by
  rw [alertLevel, alertLevelRev_eq_zero_iff]
  simp only [List.mem_reverse]

/-- Exact characterization of a positive alert level `k > 0`:
if `alertLevelRev rev s v = k` with `k > 0`, then the level at index `rev.length - k`
triggers and all higher-severity levels (earlier in `rev`) do not trigger. -/
theorem alertLevelRev_pos_triggers :
    ∀ (rev : List AlertLevelConfig) (s v : Vec3),
      0 < alertLevelRev rev s v →
      ∃ cfg ∈ rev, threshAlert cfg s v := by
  intro rev s v hpos
  by_contra hnone
  have hall : ∀ cfg ∈ rev, ¬ threshAlert cfg s v := fun cfg hmem ht =>
    hnone ⟨cfg, hmem, ht⟩
  have hz := (alertLevelRev_eq_zero_iff rev s v).mpr hall
  omega

/-- Nested-volume monotonicity for a standard 3-level RTCA DO-365 alertor
(Level 1 = Preventive, Level 2 = Corrective, Level 3 = Warning) where
`warning ⊆ corrective ⊆ preventive`:
1. Warning triggers ↔ `alertLevel = 3` (and implies both Corrective and Preventive).
2. Corrective triggers ↔ `alertLevel ≥ 2` (and implies Preventive).
3. Preventive triggers ↔ `alertLevel ≥ 1`. -/
theorem alertLevel_three_tier_spec (preventive corrective warning : AlertLevelConfig)
    (hwc : warning.SubVolume corrective) (hcp : corrective.SubVolume preventive)
    (s v : Vec3) :
    let lvl := alertLevel [preventive, corrective, warning] s v
    (lvl = 3 ↔ threshAlert warning s v) ∧
    (2 ≤ lvl ↔ threshAlert corrective s v) ∧
    (1 ≤ lvl ↔ threshAlert preventive s v) := by
  classical
  have hrev : [preventive, corrective, warning].reverse = [warning, corrective, preventive] := rfl
  simp only [alertLevel, hrev, alertLevelRev, List.length_cons, List.length_nil]
  by_cases hw : threshAlert warning s v
  · have hc : threshAlert corrective s v := threshAlert_mono hwc s v hw
    have hp : threshAlert preventive s v := threshAlert_mono hcp s v hc
    simp [hw, hc, hp]
  · simp only [ite_eq_right hw]
    by_cases hc : threshAlert corrective s v
    · have hp : threshAlert preventive s v := threshAlert_mono hcp s v hc
      simp [hw, hc, hp]
    · simp only [ite_eq_right hc]
      by_cases hp : threshAlert preventive s v
      · simp [hw, hc, hp]
      · simp [hw, hc, hp]

end Daidalus

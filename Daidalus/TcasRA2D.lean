module

public import Daidalus.TcasTau
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
# TCAS II `RA2D`: nominal tau, time of minimum tau, and `RA2D_def`

Independent real-valued translation of the remaining named lemmas of NASA DAIDALUS
`PVS/TCASII/tcasra2d.pvs`. The theory parameters are `TAU = p.time`, `DMOD = p.distance`
(`HorizontalThresholds`), and the lookahead `[B, T]` given as reals `B T` with the PVS
constraints `0 ≤ B ≤ T` as hypotheses where a statement needs them (as in
`RA2D_interval_def`). PVS `t : VAR Lookahead[B,T]` becomes a real `t` with `B ≤ t ∧ t ≤ T`;
the PVS `EXISTS (t)` in `horizontal_ra?`, `ra_tau?`, `min_tau_dot_lt` therefore ranges over
the lookahead interval, exactly as `tcasra2d.pvs` redeclares those predicates locally.
See `SOURCE_MAP.md` and `NOTICE.md`.
-/

namespace Daidalus

/-- PVS `tcasra2d.ra_tau_at(so,vo,si,vi)(t)` (does not include `cd2d[DMOD]` when diverging). -/
def raTauAt (p : HorizontalThresholds) (so vo si vi : Vec2) (t : ℝ) : Prop :=
  dot (so - si) (vo - vi) < 0 ∧
    dot ((so - si) + t • (vo - vi)) (vo - vi) ≤ 0 ∧
    sqNorm ((so - si) + t • (vo - vi)) + p.time * dot ((so - si) + t • (vo - vi)) (vo - vi) -
      p.distance ^ 2 ≤ 0

/-- PVS `tcasra2d.ra_tau?`: `EXISTS (t : Lookahead[B,T]): ra_tau_at(t)`. -/
def raTauExists (p : HorizontalThresholds) (B T : ℝ) (so vo si vi : Vec2) : Prop :=
  ∃ t : ℝ, B ≤ t ∧ t ≤ T ∧ raTauAt p so vo si vi t

/-- PVS `tcasra2d.horizontal_ra?`: `EXISTS (t : Lookahead[B,T]): horizontal_RA_at(t)`. -/
def horizontalRaExists (p : HorizontalThresholds) (B T : ℝ) (so vo si vi : Vec2) : Prop :=
  ∃ t : ℝ, B ≤ t ∧ t ≤ T ∧ horizontalRAAt p so vo si vi t

/-- PVS `tcasra2d.nominal_tau` with `to_lookahead(r) = max(B, min(T, r))`. -/
noncomputable def nominalTau (B T : ℝ) (so vo si vi : Vec2) (r : ℝ) : ℝ :=
  if vo = vi then B else max B (min T (unboundedNominalTau so vo si vi r))

/-- PVS `tcasra2d.time_of_min_tau`. -/
noncomputable def timeOfMinTau (p : HorizontalThresholds) (B T : ℝ) (so vo si vi : Vec2) : ℝ :=
  if 0 ≤ dot ((so - si) + B • (vo - vi)) (vo - vi) then B
  else if horizontalDelta p (so - si) (vo - vi) < 0 then
    nominalTau B T so vo si vi (tauCurrentMinUnbounded p so vo si vi)
  else if dot ((so - si) + T • (vo - vi)) (vo - vi) < 0 then T
  else nominalTau B T so vo si vi 0

/-- PVS `tcasra2d.min_tau_undef(s,v)`. -/
def minTauUndef (p : HorizontalThresholds) (B T : ℝ) (s v : Vec2) : Prop :=
  0 ≤ horizontalDelta p s v ∧ dot (s + B • v) v < 0 ∧ 0 ≤ dot (s + T • v) v

/-- PVS `tcasra2d.RA2D`. -/
def RA2D (p : HorizontalThresholds) (B T : ℝ) (so vo si vi : Vec2) : Prop :=
  minTauUndef p B T (so - si) (vo - vi) ∨
    horizontalRAAt p so vo si vi (timeOfMinTau p B T so vo si vi)

/-! ### Helpers -/

theorem dot_shift_mono (s v : Vec2) {x y : ℝ} (h : x ≤ y) :
    dot (s + x • v) v ≤ dot (s + y • v) v := by
  rw [dot_advance, dot_advance]
  nlinarith [mul_le_mul_of_nonneg_right h (sqNorm_nonneg v)]

theorem sqNorm_shift_sub (s v : Vec2) (x y : ℝ) :
    sqNorm (s + x • v) - sqNorm (s + y • v) =
      (x - y) * (2 * dot (s + y • v) v + sqNorm v * (x - y)) := by
  rw [sqNorm_advance, sqNorm_advance, dot_advance]
  ring

theorem clamp_between {B T t x : ℝ} (hBt : B ≤ t) (htT : t ≤ T) :
    (t ≤ max B (min T x) ∧ max B (min T x) ≤ x) ∨
      (x ≤ max B (min T x) ∧ max B (min T x) ≤ t) := by
  rcases lt_or_ge x B with h | h
  · right
    have : max B (min T x) = B := max_eq_left (le_trans (min_le_right _ _) h.le)
    rw [this]
    exact ⟨h.le, hBt⟩
  · rcases lt_or_ge T x with h' | h'
    · left
      have hmin : min T x = T := min_eq_left h'.le
      have : max B (min T x) = T := by
        rw [hmin]
        exact max_eq_right (le_trans hBt htT)
      rw [this]
      exact ⟨htT, h'.le⟩
    · have hmin : min T x = x := min_eq_right h'
      have : max B (min T x) = x := by
        rw [hmin]
        exact max_eq_right h
      rw [this]
      rcases le_total t x with h'' | h''
      · exact Or.inl ⟨h'', le_rfl⟩
      · exact Or.inr ⟨le_rfl, h''⟩

theorem nominalTau_mem (B T : ℝ) (hBT : B ≤ T) (so vo si vi : Vec2) (r : ℝ) :
    B ≤ nominalTau B T so vo si vi r ∧ nominalTau B T so vo si vi r ≤ T := by
  unfold nominalTau
  split_ifs
  · exact ⟨le_rfl, hBT⟩
  · exact ⟨le_max_left _ _, max_le hBT (min_le_left _ _)⟩

theorem timeOfMinTau_mem (p : HorizontalThresholds) (B T : ℝ) (hBT : B ≤ T)
    (so vo si vi : Vec2) :
    B ≤ timeOfMinTau p B T so vo si vi ∧ timeOfMinTau p B T so vo si vi ≤ T := by
  unfold timeOfMinTau
  split_ifs
  · exact ⟨le_rfl, hBT⟩
  · exact nominalTau_mem B T hBT _ _ _ _ _
  · exact ⟨hBT, le_rfl⟩
  · exact nominalTau_mem B T hBT _ _ _ _ _

theorem tauCurrentMinUnbounded_pos (p : HorizontalThresholds) (so vo si vi : Vec2)
    (hvi : vi ≠ vo) (hD : horizontalDelta p (so - si) (vo - vi) < 0) :
    0 < tauCurrentMinUnbounded p so vo si vi := by
  have hv : vo - vi ≠ 0 := sub_ne_zero.mpr hvi.symm
  have ha := sqNorm_pos hv
  have hσ : 0 < Real.sqrt (-horizontalDelta p (so - si) (vo - vi)) :=
    Real.sqrt_pos.mpr (by linarith)
  unfold tauCurrentMinUnbounded
  positivity

/-- `nominal_tau` stays strictly converging (shared core of `nom_tau_dot_lt2`,
`min_tau_dot_lt`). -/
theorem nominalTau_dot_neg (B T : ℝ) (so vo si vi : Vec2) (hvi : vo ≠ vi) (q : ℝ)
    (hq : 0 < q) {t : ℝ} (hBt : B ≤ t)
    (ht : dot ((so - si) + t • (vo - vi)) (vo - vi) < 0) :
    dot ((so - si) + nominalTau B T so vo si vi q • (vo - vi)) (vo - vi) < 0 := by
  have hv : vo - vi ≠ 0 := sub_ne_zero.mpr hvi
  unfold nominalTau
  rw [ite_eq_right hvi]
  have htr : dot ((so - si) + unboundedNominalTau so vo si vi q • (vo - vi)) (vo - vi) < 0 :=
    nom_tau_dot_lt so vo si vi hv q hq
  have hB := lt_of_le_of_lt (dot_shift_mono (so - si) (vo - vi) hBt) ht
  have h1 : dot ((so - si) + min T (unboundedNominalTau so vo si vi q) • (vo - vi))
      (vo - vi) < 0 :=
    lt_of_le_of_lt (dot_shift_mono _ _ (min_le_right _ _)) htr
  rcases le_total B (min T (unboundedNominalTau so vo si vi q)) with h | h
  · rw [max_eq_right h]
    exact h1
  · rw [max_eq_left h]
    exact hB

theorem dot_shift_zero_vel (s : Vec2) (t : ℝ) : dot (s + t • (0 : Vec2)) 0 = 0 := by
  rw [dot_zero_right]

theorem ne_of_dot_neg {so vo si vi : Vec2} {t : ℝ}
    (h : dot ((so - si) + t • (vo - vi)) (vo - vi) < 0) : vo ≠ vi := by
  intro hvi
  subst hvi
  rw [sub_self, dot_zero_right] at h
  exact lt_irrefl _ h

theorem timeOfMinTau_of_dot_nonneg (p : HorizontalThresholds) (B T : ℝ) (so vo si vi : Vec2)
    (h : 0 ≤ dot ((so - si) + B • (vo - vi)) (vo - vi)) :
    timeOfMinTau p B T so vo si vi = B := by
  unfold timeOfMinTau
  rw [ite_eq_left h]

theorem timeOfMinTau_of_delta_neg (p : HorizontalThresholds) (B T : ℝ) (so vo si vi : Vec2)
    (h : dot ((so - si) + B • (vo - vi)) (vo - vi) < 0)
    (hD : horizontalDelta p (so - si) (vo - vi) < 0) :
    timeOfMinTau p B T so vo si vi =
      nominalTau B T so vo si vi (tauCurrentMinUnbounded p so vo si vi) := by
  unfold timeOfMinTau
  rw [ite_eq_right (not_le.mpr h), ite_eq_left hD]

theorem timeOfMinTau_of_T_neg (p : HorizontalThresholds) (B T : ℝ) (so vo si vi : Vec2)
    (h : dot ((so - si) + B • (vo - vi)) (vo - vi) < 0)
    (hD : 0 ≤ horizontalDelta p (so - si) (vo - vi))
    (hT : dot ((so - si) + T • (vo - vi)) (vo - vi) < 0) :
    timeOfMinTau p B T so vo si vi = T := by
  unfold timeOfMinTau
  rw [ite_eq_right (not_le.mpr h), ite_eq_right (not_lt.mpr hD), ite_eq_left hT]

theorem timeOfMinTau_of_T_nonneg (p : HorizontalThresholds) (B T : ℝ) (so vo si vi : Vec2)
    (h : dot ((so - si) + B • (vo - vi)) (vo - vi) < 0)
    (hD : 0 ≤ horizontalDelta p (so - si) (vo - vi))
    (hT : 0 ≤ dot ((so - si) + T • (vo - vi)) (vo - vi)) :
    timeOfMinTau p B T so vo si vi = nominalTau B T so vo si vi 0 := by
  unfold timeOfMinTau
  rw [ite_eq_right (not_le.mpr h), ite_eq_right (not_lt.mpr hD), ite_eq_right (not_lt.mpr hT)]

theorem tau_current_ge_of_between (p : HorizontalThresholds) (so vo si vi : Vec2)
    (hvi : vi ≠ vo) (hD : horizontalDelta p (so - si) (vo - vi) < 0) (t m : ℝ)
    (ht : dot ((so - si) + t • (vo - vi)) (vo - vi) < 0)
    (hm : dot ((so - si) + m • (vo - vi)) (vo - vi) < 0)
    (hb : (t ≤ m ∧ m ≤ unboundedNominalTau so vo si vi
            (tauCurrentMinUnbounded p so vo si vi)) ∨
          (unboundedNominalTau so vo si vi (tauCurrentMinUnbounded p so vo si vi) ≤ m ∧
            m ≤ t)) :
    tauCurrent p (so + m • vo) vo (si + m • vi) vi ≤
      tauCurrent p (so + t • vo) vo (si + t • vi) vi := by
  rcases hb with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rcases h1.eq_or_lt with h | h
    · rw [h]
    · exact le_of_lt (tau_current_decreasing p so vo si vi t m hvi hD ⟨ht, hm, h, h2⟩)
  · rcases h2.eq_or_lt with h | h
    · rw [h]
    · exact le_of_lt (tau_current_increasing p so vo si vi m t hvi hD ⟨hm, ht, h, h1⟩)

theorem horizontalRAAt_iff (p : HorizontalThresholds) (so vo si vi : Vec2) (t : ℝ)
    (ht : 0 ≤ t) :
    horizontalRAAt p so vo si vi t ↔
      (sqNorm ((so - si) + t • (vo - vi)) ≤ p.distance ^ 2 ∨
        (p.distance ^ 2 < sqNorm ((so - si) + t • (vo - vi)) ∧ raTauAt p so vo si vi t)) :=
  horizontal_RA_at_rewrite p so vo si vi t ht

theorem horizontalRAAt_of_raTauAt (p : HorizontalThresholds) (so vo si vi : Vec2) (t : ℝ)
    (ht : 0 ≤ t) (h : raTauAt p so vo si vi t) : horizontalRAAt p so vo si vi t := by
  rw [horizontalRAAt_iff p so vo si vi t ht]
  by_cases hle : sqNorm ((so - si) + t • (vo - vi)) ≤ p.distance ^ 2
  · exact Or.inl hle
  · exact Or.inr ⟨lt_of_not_ge hle, h⟩

/-! ### Named lemmas of `tcasra2d.pvs` -/

/-- Port of PVS `tcasra2d.nom_tau_dot_lt2` (PVS variable `p : posreal` is `q`, and
`t : Lookahead[B,T]` is `t` with `B ≤ t ∧ t ≤ T`). The PVS hypothesis `s*v<0` is kept even
though the proof does not need it. -/
theorem nom_tau_dot_lt2 (B T : ℝ) (so vo si vi : Vec2) (q : ℝ) (hq : 0 < q) (t : ℝ)
    (ht : B ≤ t ∧ t ≤ T) :
    dot (so - si) (vo - vi) < 0 ∧ dot ((so - si) + t • (vo - vi)) (vo - vi) < 0 →
      dot ((so - si) + nominalTau B T so vo si vi q • (vo - vi)) (vo - vi) < 0 := by
  rintro ⟨_, hw⟩
  exact nominalTau_dot_neg B T so vo si vi (ne_of_dot_neg hw) q hq ht.1 hw

/-- Port of PVS `tcasra2d.min_tau_dot_lt`. -/
theorem min_tau_dot_lt (p : HorizontalThresholds) (B T : ℝ) (so vo si vi : Vec2) :
    horizontalDelta p (so - si) (vo - vi) < 0 →
    (∃ t : ℝ, B ≤ t ∧ t ≤ T ∧ dot ((so - si) + t • (vo - vi)) (vo - vi) < 0) →
      dot ((so - si) + timeOfMinTau p B T so vo si vi • (vo - vi)) (vo - vi) < 0 := by
  intro hD ⟨t, hBt, _, ht⟩
  have hvne := ne_of_dot_neg ht
  have hwB := lt_of_le_of_lt (dot_shift_mono (so - si) (vo - vi) hBt) ht
  rw [timeOfMinTau_of_delta_neg p B T so vo si vi hwB hD]
  exact nominalTau_dot_neg B T so vo si vi hvne _
    (tauCurrentMinUnbounded_pos p so vo si vi hvne.symm hD) hBt ht

/-- Port of PVS `tcasra2d.nominal_tau_min`. -/
theorem nominal_tau_min (p : HorizontalThresholds) (B T : ℝ) (so vo si vi : Vec2) (t : ℝ)
    (ht : B ≤ t ∧ t ≤ T) :
    horizontalDelta p (so - si) (vo - vi) < 0 ∧
        dot ((so - si) + t • (vo - vi)) (vo - vi) < 0 →
      tauCurrent p (so + t • vo) vo (si + t • vi) vi ≥
        tauCurrent p (so + timeOfMinTau p B T so vo si vi • vo) vo
          (si + timeOfMinTau p B T so vo si vi • vi) vi := by
  rintro ⟨hD, hw⟩
  have hvne := ne_of_dot_neg hw
  have hwB := lt_of_le_of_lt (dot_shift_mono (so - si) (vo - vi) ht.1) hw
  have hm := min_tau_dot_lt p B T so vo si vi hD ⟨t, ht.1, ht.2, hw⟩
  have hmt : timeOfMinTau p B T so vo si vi =
      max B (min T (unboundedNominalTau so vo si vi
        (tauCurrentMinUnbounded p so vo si vi))) := by
    rw [timeOfMinTau_of_delta_neg p B T so vo si vi hwB hD]
    unfold nominalTau
    rw [ite_eq_right hvne]
  have hb := clamp_between (x := unboundedNominalTau so vo si vi
    (tauCurrentMinUnbounded p so vo si vi)) ht.1 ht.2
  rw [← hmt] at hb
  exact tau_current_ge_of_between p so vo si vi hvne.symm hD t _ hw hm hb

/-- Port of PVS `tcasra2d.min_tau_Delta_nonneg`. -/
theorem min_tau_Delta_nonneg (p : HorizontalThresholds) (B T : ℝ) (so vo si vi : Vec2)
    (hD : 0 ≤ horizontalDelta p (so - si) (vo - vi)) :
    ∀ t : ℝ, B ≤ t ∧ t ≤ T →
      sqNorm ((so - si) + t • (vo - vi)) ≥
        sqNorm ((so - si) + timeOfMinTau p B T so vo si vi • (vo - vi)) := by
  rintro t ⟨hBt, htT⟩
  have ha := sqNorm_nonneg (vo - vi)
  by_cases h1 : 0 ≤ dot ((so - si) + B • (vo - vi)) (vo - vi)
  · rw [timeOfMinTau_of_dot_nonneg p B T so vo si vi h1]
    have := sqNorm_shift_sub (so - si) (vo - vi) t B
    have h2 : 0 ≤ (t - B) * (2 * dot ((so - si) + B • (vo - vi)) (vo - vi) +
        sqNorm (vo - vi) * (t - B)) :=
      mul_nonneg (by linarith) (by nlinarith [mul_nonneg ha (sub_nonneg.mpr hBt)])
    linarith
  · have h1' := not_le.mp h1
    by_cases h3 : dot ((so - si) + T • (vo - vi)) (vo - vi) < 0
    · rw [timeOfMinTau_of_T_neg p B T so vo si vi h1' hD h3]
      have := sqNorm_shift_sub (so - si) (vo - vi) t T
      have h2 : 0 ≤ (t - T) * (2 * dot ((so - si) + T • (vo - vi)) (vo - vi) +
          sqNorm (vo - vi) * (t - T)) := by
        apply mul_nonneg_of_nonpos_of_nonpos (by linarith)
        nlinarith [mul_nonneg ha (sub_nonneg.mpr htT)]
      linarith
    · have h3' := not_lt.mp h3
      rw [timeOfMinTau_of_T_nonneg p B T so vo si vi h1' hD h3']
      have hvne := ne_of_dot_neg h1'
      have hapos := sqNorm_pos (sub_ne_zero.mpr hvne)
      have hts := unboundedNominalTau_mul so vo si vi (sub_ne_zero.mpr hvne) 0
      set ts := unboundedNominalTau so vo si vi 0 with hts_def
      have hBts : B ≤ ts := by
        by_contra hlt
        have hlt' := not_le.mp hlt
        rw [dot_advance] at h1'
        nlinarith
      have htsT : ts ≤ T := by
        by_contra hlt
        have hlt' := not_le.mp hlt
        rw [dot_advance] at h3'
        nlinarith
      have hm : nominalTau B T so vo si vi 0 = ts := by
        unfold nominalTau
        rw [ite_eq_right hvne, min_eq_right htsT, max_eq_right hBts]
      rw [hm]
      have hw0 : dot ((so - si) + ts • (vo - vi)) (vo - vi) = 0 := by
        rw [dot_advance]
        nlinarith
      have := sqNorm_shift_sub (so - si) (vo - vi) t ts
      rw [hw0] at this
      nlinarith [mul_self_nonneg (t - ts), mul_nonneg ha (mul_self_nonneg (t - ts))]

/-- `ra_tau_at` failing to be strictly converging is incompatible with `Delta < 0`. -/
theorem raTauAt_dot_neg (p : HorizontalThresholds) (so vo si vi : Vec2) (t : ℝ)
    (hD : horizontalDelta p (so - si) (vo - vi) < 0) (h : raTauAt p so vo si vi t) :
    dot ((so - si) + t • (vo - vi)) (vo - vi) < 0 := by
  obtain ⟨_, hw, hq⟩ := h
  rcases hw.lt_or_eq with hlt | heq
  · exact hlt
  · exfalso
    have hid := sqNorm_sub_mul p ((so - si) + t • (vo - vi)) (vo - vi)
    rw [horizontalDelta_shift, heq] at hid
    rw [heq] at hq
    have ha := sqNorm_nonneg (vo - vi)
    nlinarith [mul_nonneg ha (by linarith : 0 ≤ p.distance ^ 2 -
      sqNorm ((so - si) + t • (vo - vi)))]

/-- Port of PVS `tcasra2d.min_tau_def`. -/
theorem min_tau_def (p : HorizontalThresholds) (B T : ℝ) (hBT : B ≤ T)
    (so vo si vi : Vec2) :
    horizontalDelta p (so - si) (vo - vi) < 0 →
      (raTauExists p B T so vo si vi ↔
        raTauAt p so vo si vi (timeOfMinTau p B T so vo si vi)) := by
  intro hD
  constructor
  · rintro ⟨t, hBt, htT, hra⟩
    have hw := raTauAt_dot_neg p so vo si vi t hD hra
    obtain ⟨hd, _, hq⟩ := hra
    have hm := min_tau_dot_lt p B T so vo si vi hD ⟨t, hBt, htT, hw⟩
    have hmin := nominal_tau_min p B T so vo si vi t ⟨hBt, htT⟩ ⟨hD, hw⟩
    rw [tauCurrent_shift, tauCurrent_shift] at hmin
    have hft : tauModDef p ((so - si) + t • (vo - vi)) (vo - vi) ≤ p.time :=
      (tauModDef_le_iff p _ _ hw).mpr hq
    have hfm := le_trans hmin hft
    exact ⟨hd, hm.le, (tauModDef_le_iff p _ _ hm).mp hfm⟩
  · intro h
    exact ⟨_, (timeOfMinTau_mem p B T hBT so vo si vi).1,
      (timeOfMinTau_mem p B T hBT so vo si vi).2, h⟩

/-- Port of PVS `tcasra2d.min_tau_def_B_dot_nonneg`. -/
theorem min_tau_def_B_dot_nonneg (p : HorizontalThresholds) (B T : ℝ) (hBT : B ≤ T)
    (so vo si vi : Vec2) :
    dot ((so - si) + B • (vo - vi)) (vo - vi) ≥ 0 →
      (raTauExists p B T so vo si vi ↔
        raTauAt p so vo si vi (timeOfMinTau p B T so vo si vi)) := by
  intro h
  rw [timeOfMinTau_of_dot_nonneg p B T so vo si vi h]
  constructor
  · rintro ⟨t, hBt, htT, hd, hw, hq⟩
    have hw' : dot ((so - si) + t • (vo - vi)) (vo - vi) =
        dot ((so - si) + B • (vo - vi)) (vo - vi) + (t - B) * sqNorm (vo - vi) := by
      rw [dot_advance, dot_advance]; ring
    have ha := sqNorm_nonneg (vo - vi)
    have hv : vo - vi ≠ 0 := by
      intro hv0
      rw [hv0, dot_zero_right] at hd
      exact lt_irrefl _ hd
    have hapos := sqNorm_pos hv
    have htB : t = B := by
      have h1 : (t - B) * sqNorm (vo - vi) ≤ 0 := by linarith
      have h2 : 0 ≤ (t - B) * sqNorm (vo - vi) := mul_nonneg (by linarith) ha
      have h3 : (t - B) * sqNorm (vo - vi) = 0 := le_antisymm h1 h2
      rcases mul_eq_zero.mp h3 with h4 | h4
      · linarith
      · exact absurd h4 hapos.ne'
    rw [← htB]
    exact ⟨hd, hw, hq⟩
  · intro h'
    exact ⟨B, le_rfl, hBT, h'⟩

/-- Port of PVS `tcasra2d.nominal_tau_def`. -/
theorem nominal_tau_def (p : HorizontalThresholds) (B T : ℝ) (hBT : B ≤ T)
    (so vo si vi : Vec2) :
    raTauExists p B T so vo si vi ↔
      raTauAt p so vo si vi (nominalTau B T so vo si vi p.time) := by
  constructor
  · rintro ⟨t, hBt, htT, hd, hw, hq⟩
    have hvne : vo ≠ vi := by
      intro hvi
      subst hvi
      rw [sub_self, dot_zero_right] at hd
      exact lt_irrefl _ hd
    have hapos := sqNorm_pos (sub_ne_zero.mpr hvne)
    have hts := unboundedNominalTau_mul so vo si vi (sub_ne_zero.mpr hvne) p.time
    set ts := unboundedNominalTau so vo si vi p.time with hts_def
    have hm : nominalTau B T so vo si vi p.time = max B (min T ts) := by
      unfold nominalTau
      rw [ite_eq_right hvne]
    rw [hm]
    set m := max B (min T ts) with hm_def
    have hsq : (m - ts) ^ 2 ≤ (t - ts) ^ 2 := by
      rcases lt_or_ge ts B with h | h
      · have : m = B := max_eq_left (le_trans (min_le_right _ _) h.le)
        rw [this]
        nlinarith
      · rcases lt_or_ge T ts with h' | h'
        · have : m = T := by
            rw [hm_def, min_eq_left h'.le]
            exact max_eq_right hBT
          rw [this]
          nlinarith
        · have : m = ts := by
            rw [hm_def, min_eq_right h']
            exact max_eq_right h
          rw [this]
          nlinarith [sq_nonneg (t - ts)]
    have hmB : B ≤ m := le_max_left _ _
    have hmT : m ≤ T := max_le hBT (min_le_left _ _)
    have hwm : dot ((so - si) + m • (vo - vi)) (vo - vi) ≤ 0 := by
      have hts0 : dot ((so - si) + ts • (vo - vi)) (vo - vi) ≤ 0 := by
        rw [dot_advance]
        have := p.time_nonneg
        nlinarith
      have h1 : dot ((so - si) + min T ts • (vo - vi)) (vo - vi) ≤ 0 :=
        le_trans (dot_shift_mono _ _ (min_le_right _ _)) hts0
      have h2 : dot ((so - si) + B • (vo - vi)) (vo - vi) ≤ 0 :=
        le_trans (dot_shift_mono _ _ hBt) hw
      rcases le_total B (min T ts) with h | h
      · rw [hm_def, max_eq_right h]; exact h1
      · rw [hm_def, max_eq_left h]; exact h2
    refine ⟨hd, hwm, ?_⟩
    have hdiff : (sqNorm ((so - si) + t • (vo - vi)) +
          p.time * dot ((so - si) + t • (vo - vi)) (vo - vi) - p.distance ^ 2) -
        (sqNorm ((so - si) + m • (vo - vi)) +
          p.time * dot ((so - si) + m • (vo - vi)) (vo - vi) - p.distance ^ 2) =
        sqNorm (vo - vi) * ((t - ts) ^ 2 - (m - ts) ^ 2) := by
      rw [sqNorm_advance, sqNorm_advance, dot_advance, dot_advance]
      linear_combination (2 * (t - m)) * hts
    have : 0 ≤ sqNorm (vo - vi) * ((t - ts) ^ 2 - (m - ts) ^ 2) :=
      mul_nonneg hapos.le (by linarith)
    linarith
  · intro h
    exact ⟨_, (nominalTau_mem B T hBT so vo si vi p.time).1,
      (nominalTau_mem B T hBT so vo si vi p.time).2, h⟩

/-- Port of PVS `tcasra2d.ra_tau_def`. -/
theorem ra_tau_def (p : HorizontalThresholds) (B T : ℝ) (hB : 0 ≤ B) (so vo si vi : Vec2) :
    dot ((so - si) + B • (vo - vi)) (vo - vi) < 0 →
      (raTauExists p B T so vo si vi ↔ horizontalRaExists p B T so vo si vi) := by
  intro hwB
  have hvne := ne_of_dot_neg hwB
  have hapos := sqNorm_pos (sub_ne_zero.mpr hvne)
  have hd : dot (so - si) (vo - vi) < 0 := by
    rw [dot_advance] at hwB
    nlinarith [mul_nonneg hB hapos.le]
  constructor
  · rintro ⟨t, hBt, htT, h⟩
    exact ⟨t, hBt, htT, horizontalRAAt_of_raTauAt p so vo si vi t (le_trans hB hBt) h⟩
  · rintro ⟨t, hBt, htT, h⟩
    have ht0 : 0 ≤ t := le_trans hB hBt
    rw [horizontalRAAt_iff p so vo si vi t ht0] at h
    rcases h with hle | ⟨_, hra⟩
    · -- `|s + t v|^2 ≤ D^2`: use the time of closest approach if it is earlier than `t`
      by_cases hwt : dot ((so - si) + t • (vo - vi)) (vo - vi) ≤ 0
      · refine ⟨t, hBt, htT, hd, hwt, ?_⟩
        nlinarith [p.time_nonneg, mul_nonneg p.time_nonneg (neg_nonneg.mpr hwt)]
      · have hwt' := not_le.mp hwt
        set c := -dot (so - si) (vo - vi) / sqNorm (vo - vi) with hc
        have hca : sqNorm (vo - vi) * c = -dot (so - si) (vo - vi) := by
          rw [hc]; field_simp
        have hBc : B < c := by
          by_contra hlt
          have hlt' := not_lt.mp hlt
          rw [dot_advance] at hwB
          nlinarith
        have hct : c < t := by
          by_contra hlt
          have hlt' := not_lt.mp hlt
          rw [dot_advance] at hwt'
          nlinarith
        have hw0 : dot ((so - si) + c • (vo - vi)) (vo - vi) = 0 := by
          rw [dot_advance]; nlinarith
        have hsq := sqNorm_shift_sub (so - si) (vo - vi) t c
        rw [hw0] at hsq
        refine ⟨c, hBc.le, le_trans hct.le htT, hd, hw0.le, ?_⟩
        rw [hw0]
        nlinarith [mul_nonneg hapos.le (mul_self_nonneg (t - c))]
    · exact ⟨t, hBt, htT, hra⟩

/-- Port of PVS `tcasra2d.RA2D_def`. -/
theorem RA2D_def (p : HorizontalThresholds) (B T : ℝ) (hB : 0 ≤ B) (hBT : B ≤ T)
    (so vo si vi : Vec2) :
    horizontalRaExists p B T so vo si vi ↔ RA2D p B T so vo si vi := by
  have ha := sqNorm_nonneg (vo - vi)
  constructor
  · rintro ⟨t, hBt, htT, h⟩
    have ht0 : 0 ≤ t := le_trans hB hBt
    have hrew := (horizontalRAAt_iff p so vo si vi t ht0).mp h
    unfold RA2D
    by_cases h1 : 0 ≤ dot ((so - si) + B • (vo - vi)) (vo - vi)
    · right
      rw [timeOfMinTau_of_dot_nonneg p B T so vo si vi h1]
      rcases hrew with hle | ⟨_, hra⟩
      · have hsub := sqNorm_shift_sub (so - si) (vo - vi) t B
        have h2 : 0 ≤ (t - B) * (2 * dot ((so - si) + B • (vo - vi)) (vo - vi) +
            sqNorm (vo - vi) * (t - B)) :=
          mul_nonneg (by linarith) (by nlinarith [mul_nonneg ha (sub_nonneg.mpr hBt)])
        rw [horizontalRAAt_iff p so vo si vi B hB]
        exact Or.inl (by linarith)
      · have hex : raTauExists p B T so vo si vi := ⟨t, hBt, htT, hra⟩
        have := (min_tau_def_B_dot_nonneg p B T hBT so vo si vi h1).mp hex
        rw [timeOfMinTau_of_dot_nonneg p B T so vo si vi h1] at this
        exact horizontalRAAt_of_raTauAt p so vo si vi B hB this
    · have h1' := not_le.mp h1
      by_cases hD : horizontalDelta p (so - si) (vo - vi) < 0
      · right
        rcases hrew with hle | ⟨_, hra⟩
        · exfalso
          have hid := sqNorm_sub_mul p ((so - si) + t • (vo - vi)) (vo - vi)
          rw [horizontalDelta_shift] at hid
          nlinarith [mul_nonneg ha (by linarith : 0 ≤ p.distance ^ 2 -
            sqNorm ((so - si) + t • (vo - vi))),
            sq_nonneg (dot ((so - si) + t • (vo - vi)) (vo - vi))]
        · have := (min_tau_def p B T hBT so vo si vi hD).mp ⟨t, hBt, htT, hra⟩
          exact horizontalRAAt_of_raTauAt p so vo si vi _
            (le_trans hB (timeOfMinTau_mem p B T hBT so vo si vi).1) this
      · have hD' := not_lt.mp hD
        by_cases h3 : dot ((so - si) + T • (vo - vi)) (vo - vi) < 0
        · right
          rw [timeOfMinTau_of_T_neg p B T so vo si vi h1' hD' h3]
          rcases hrew with hle | ⟨_, hra⟩
          · have hmin := min_tau_Delta_nonneg p B T so vo si vi hD' t ⟨hBt, htT⟩
            rw [timeOfMinTau_of_T_neg p B T so vo si vi h1' hD' h3] at hmin
            rw [horizontalRAAt_iff p so vo si vi T (le_trans hB hBT)]
            exact Or.inl (le_trans hmin hle)
          · apply horizontalRAAt_of_raTauAt p so vo si vi T (le_trans hB hBT)
            rcases htT.eq_or_lt with heq | hlt
            · rw [← heq]
              exact hra
            · obtain ⟨hd, _, hq⟩ := hra
              have hwt : dot ((so - si) + t • (vo - vi)) (vo - vi) < 0 :=
                lt_of_le_of_lt (dot_shift_mono _ _ hlt.le) h3
              have hdec := tau_current_decreasing_Delta_nonneg p so vo si vi t T
                (ne_of_dot_neg h1').symm ⟨hD', hwt, h3, hlt⟩
              rw [tauCurrent_shift, tauCurrent_shift] at hdec
              have hft : tauModDef p ((so - si) + t • (vo - vi)) (vo - vi) ≤ p.time :=
                (tauModDef_le_iff p _ _ hwt).mpr hq
              exact ⟨hd, h3.le, (tauModDef_le_iff p _ _ h3).mp (le_trans hdec.le hft)⟩
        · left
          exact ⟨hD', h1', not_lt.mp h3⟩
  · rintro (⟨hD, hwB, hwT⟩ | h)
    · have hvne := ne_of_dot_neg hwB
      have hapos := sqNorm_pos (sub_ne_zero.mpr hvne)
      set c := -dot (so - si) (vo - vi) / sqNorm (vo - vi) with hc
      have hca : sqNorm (vo - vi) * c = -dot (so - si) (vo - vi) := by
        rw [hc]; field_simp
      have hBc : B ≤ c := by
        by_contra hlt
        have hlt' := not_le.mp hlt
        rw [dot_advance] at hwB
        nlinarith [mul_lt_mul_of_pos_right hlt' hapos]
      have hcT : c ≤ T := by
        by_contra hlt
        have hlt' := not_le.mp hlt
        rw [dot_advance] at hwT
        nlinarith [mul_lt_mul_of_pos_right hlt' hapos]
      have hw0 : dot ((so - si) + c • (vo - vi)) (vo - vi) = 0 := by
        rw [dot_advance]; nlinarith
      have hid := sqNorm_sub_mul p ((so - si) + c • (vo - vi)) (vo - vi)
      rw [horizontalDelta_shift, hw0] at hid
      have hle : sqNorm ((so - si) + c • (vo - vi)) ≤ p.distance ^ 2 := by
        by_contra hgt
        have hgt' := not_le.mp hgt
        nlinarith [mul_pos hapos (sub_pos.mpr hgt')]
      refine ⟨c, hBc, hcT, ?_⟩
      rw [horizontalRAAt_iff p so vo si vi c (le_trans hB hBc)]
      exact Or.inl hle
    · exact ⟨_, (timeOfMinTau_mem p B T hBT so vo si vi).1,
        (timeOfMinTau_mem p B T hBT so vo si vi).2, h⟩

end Daidalus

module

public import Daidalus.Vertical
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Vertical well-clear threshold sensitivity properties

Independent translation of all ten named lemmas in NASA DAIDALUS
`PVS/WellClear/vertical_WCV_props.pvs`. See `SOURCE_MAP.md` and `NOTICE.md`.
-/

namespace Daidalus

/-- Port of PVS `vertical_WCV_props.Theta_H_sub2`. -/
theorem Theta_H_sub2 (zthr₁ zthr₂ sz vz : ℝ) (hv : vz ≠ 0) :
    thetaH zthr₁ sz vz (-1) - thetaH zthr₂ sz vz (-1) = (zthr₂ - zthr₁) / |vz| := by
  rcases lt_or_gt_of_ne hv with hv | hv
  · simp only [thetaH, ite_eq_left hv, abs_of_neg hv, neg_mul_neg, one_mul]
    field_simp [ne_of_lt hv]
    ring
  · simp only [thetaH, ite_eq_right (not_lt.mpr hv.le), abs_of_pos hv, neg_one_mul, mul_one]
    field_simp [ne_of_gt hv]
    ring

/-- Port of PVS `vertical_WCV_props.Theta_H_ge2`. -/
theorem Theta_H_ge2 (zthr₁ zthr₂ sz vz : ℝ) (hv : vz ≠ 0) (hle : zthr₁ ≤ zthr₂) :
    thetaH zthr₂ sz vz (-1) ≤ thetaH zthr₁ sz vz (-1) := by
  have hsub := Theta_H_sub2 zthr₁ zthr₂ sz vz hv
  have hnn : 0 ≤ (zthr₂ - zthr₁) / |vz| := div_nonneg (by linarith) (abs_nonneg vz)
  linarith

private theorem verticalWCV_tcoa_mono (tcoa₁ tcoa₂ zthr : ℝ)
    (ht₁ : 0 ≤ tcoa₁) (ht₂ : 0 ≤ tcoa₂) (hz : 0 < zthr) (hle : tcoa₁ ≤ tcoa₂)
    (sz vz : ℝ) :
    verticalWCV ⟨tcoa₁, zthr, ht₁, hz⟩ sz vz →
      verticalWCV ⟨tcoa₂, zthr, ht₂, hz⟩ sz vz := by
  rintro (h | ⟨h1, h2⟩)
  · exact Or.inl h
  · exact Or.inr ⟨h1, le_trans h2 hle⟩

private theorem coalt_entry_le (tcoa₁ tcoa₂ zthr : ℝ)
    (ht₁ : 0 ≤ tcoa₁) (ht₂ : 0 ≤ tcoa₂) (hz : 0 < zthr) (hle : tcoa₁ ≤ tcoa₂)
    (sz vz : ℝ) (hv : vz ≠ 0) :
    (coaltEntryExit ⟨tcoa₂, zthr, ht₂, hz⟩ sz vz).1 ≤
      (coaltEntryExit ⟨tcoa₁, zthr, ht₁, hz⟩ sz vz).1 := by
  apply Theta_H_ge2 _ _ sz vz hv
  exact max_le_max_left zthr (mul_le_mul_of_nonneg_left hle (abs_nonneg vz))

private theorem coalt_exit_eq (tcoa₁ tcoa₂ zthr : ℝ)
    (ht₁ : 0 ≤ tcoa₁) (ht₂ : 0 ≤ tcoa₂) (hz : 0 < zthr) (sz vz : ℝ) :
    (coaltEntryExit ⟨tcoa₁, zthr, ht₁, hz⟩ sz vz).2 =
      (coaltEntryExit ⟨tcoa₂, zthr, ht₂, hz⟩ sz vz).2 := rfl

private theorem vertical_interval_nonempty_nonzero {p : VerticalThresholds} {w : Lookahead}
    {sz vz : ℝ} (hv : vz ≠ 0) (hn : (verticalInterval p w sz vz).Nonempty) :
    ¬ (w.finish < (coaltEntryExit p sz vz).1 ∨ (coaltEntryExit p sz vz).2 < w.start) ∧
    (verticalInterval p w sz vz).entry = max w.start (coaltEntryExit p sz vz).1 ∧
    (verticalInterval p w sz vz).exit = min w.finish (coaltEntryExit p sz vz).2 := by
  classical
  by_cases ho : w.finish < (coaltEntryExit p sz vz).1 ∨ (coaltEntryExit p sz vz).2 < w.start
  · exfalso
    have heq : verticalInterval p w sz vz = EntryExit.empty w := by
      simp only [verticalInterval, ite_eq_right hv, dite_eq_left ho]
    rw [heq] at hn
    change w.finish ≤ w.start at hn
    linarith [w.valid]
  · refine ⟨ho, ?_, ?_⟩
    · simp only [verticalInterval, ite_eq_right hv, dite_eq_right ho]
    · simp only [verticalInterval, ite_eq_right hv, dite_eq_right ho]

/-- Port of PVS `vertical_WCV_props.vertical_entry_tcoa_ge_0`. -/
theorem vertical_entry_tcoa_ge_0 (tcoa₁ tcoa₂ zthr : ℝ)
    (ht₁ : 0 ≤ tcoa₁) (ht₂ : 0 ≤ tcoa₂) (hz : 0 < zthr) (hle : tcoa₁ ≤ tcoa₂)
    (w : Lookahead) (sz vz : ℝ) :
    let i₁ := verticalInterval ⟨tcoa₁, zthr, ht₁, hz⟩ w sz vz
    let i₂ := verticalInterval ⟨tcoa₂, zthr, ht₂, hz⟩ w sz vz
    i₁.Nonempty → i₂.Nonempty ∧ 0 ≤ i₁.entry - i₂.entry := by
  intro i₁ i₂ hnn₁
  have hw₁ : verticalWCVAt ⟨tcoa₁, zthr, ht₁, hz⟩ sz vz i₁.entry :=
    (vertical_WCV_interval_def _ w sz vz i₁.entry i₁.entry_bounds).mpr ⟨le_rfl, hnn₁⟩
  have hw₂ : verticalWCVAt ⟨tcoa₂, zthr, ht₂, hz⟩ sz vz i₁.entry :=
    verticalWCV_tcoa_mono tcoa₁ tcoa₂ zthr ht₁ ht₂ hz hle _ vz hw₁
  have hmem₂ : i₂.Mem i₁.entry :=
    (vertical_WCV_interval_def _ w sz vz i₁.entry i₁.entry_bounds).mp hw₂
  exact ⟨le_trans hmem₂.1 hmem₂.2, by linarith [hmem₂.1]⟩

/-- Port of PVS `vertical_WCV_props.vertical_exit_tcoa_eq_0`. -/
theorem vertical_exit_tcoa_eq_0 (tcoa₁ tcoa₂ zthr : ℝ)
    (ht₁ : 0 ≤ tcoa₁) (ht₂ : 0 ≤ tcoa₂) (hz : 0 < zthr) (hle : tcoa₁ ≤ tcoa₂)
    (w : Lookahead) (sz vz : ℝ) :
    let i₁ := verticalInterval ⟨tcoa₁, zthr, ht₁, hz⟩ w sz vz
    let i₂ := verticalInterval ⟨tcoa₂, zthr, ht₂, hz⟩ w sz vz
    i₁.Nonempty → i₁.exit - i₂.exit = 0 := by
  intro i₁ i₂ hnn₁
  have hnn₂ := (vertical_entry_tcoa_ge_0 tcoa₁ tcoa₂ zthr ht₁ ht₂ hz hle w sz vz hnn₁).1
  by_cases hv : vz = 0
  · subst vz
    by_cases hsz : |sz| ≤ zthr
    · simp [i₁, i₂, verticalInterval, hsz, EntryExit.whole]
    · exfalso
      have : i₁ = EntryExit.empty w := by simp [i₁, verticalInterval, hsz]
      rw [this] at hnn₁
      change w.finish ≤ w.start at hnn₁
      linarith [w.valid]
  · have h1 := vertical_interval_nonempty_nonzero hv hnn₁
    have h2 := vertical_interval_nonempty_nonzero hv hnn₂
    rw [h1.2.2, h2.2.2, coalt_exit_eq tcoa₁ tcoa₂ zthr ht₁ ht₂ hz sz vz]
    ring

/-- Port of PVS `vertical_WCV_props.vertical_entry_tcoa_singleton`. -/
theorem vertical_entry_tcoa_singleton (tcoa₁ tcoa₂ zthr : ℝ)
    (ht₁ : 0 ≤ tcoa₁) (ht₂ : 0 ≤ tcoa₂) (hz : 0 < zthr) (hle : tcoa₁ ≤ tcoa₂)
    (w : Lookahead) (sz vz : ℝ) :
    let i₁ := verticalInterval ⟨tcoa₁, zthr, ht₁, hz⟩ w sz vz
    let i₂ := verticalInterval ⟨tcoa₂, zthr, ht₂, hz⟩ w sz vz
    i₁.Nonempty ∧ i₂.Singleton → i₁.entry = i₂.entry ∧ i₁.exit = i₂.exit := by
  intro i₁ i₂ ⟨hnn₁, hsing₂⟩
  have hge := (vertical_entry_tcoa_ge_0 tcoa₁ tcoa₂ zthr ht₁ ht₂ hz hle w sz vz hnn₁).2
  have hex := vertical_exit_tcoa_eq_0 tcoa₁ tcoa₂ zthr ht₁ ht₂ hz hle w sz vz hnn₁
  change i₁.entry ≤ i₁.exit at hnn₁
  change i₂.entry = i₂.exit at hsing₂
  exact ⟨by linarith, by linarith⟩

/-- Port of PVS `vertical_WCV_props.vertical_entry_tcoa_vz_eq_0`. -/
theorem vertical_entry_tcoa_vz_eq_0 (tcoa₁ tcoa₂ zthr : ℝ)
    (ht₁ : 0 ≤ tcoa₁) (ht₂ : 0 ≤ tcoa₂) (hz : 0 < zthr) (_hle : tcoa₁ ≤ tcoa₂)
    (w : Lookahead) (sz vz : ℝ) :
    let i₁ := verticalInterval ⟨tcoa₁, zthr, ht₁, hz⟩ w sz vz
    let i₂ := verticalInterval ⟨tcoa₂, zthr, ht₂, hz⟩ w sz vz
    i₁.Nonempty ∧ vz = 0 → i₁.entry - i₂.entry = 0 := by
  intro i₁ i₂ ⟨hnn₁, hv⟩
  subst vz
  by_cases hsz : |sz| ≤ zthr
  · simp [i₁, i₂, verticalInterval, hsz, EntryExit.whole]
  · exfalso
    have : i₁ = EntryExit.empty w := by simp [i₁, verticalInterval, hsz]
    rw [this] at hnn₁
    change w.finish ≤ w.start at hnn₁
    linarith [w.valid]

/-- Port of PVS `vertical_WCV_props.vertical_entry_tcoa_leq_a`. -/
theorem vertical_entry_tcoa_leq_a (tcoa₁ tcoa₂ zthr : ℝ)
    (ht₁ : 0 ≤ tcoa₁) (ht₂ : 0 ≤ tcoa₂) (hz : 0 < zthr) (hle : tcoa₁ ≤ tcoa₂)
    (w : Lookahead) (sz vz : ℝ) (hv : vz ≠ 0) :
    let i₁ := verticalInterval ⟨tcoa₁, zthr, ht₁, hz⟩ w sz vz
    let i₂ := verticalInterval ⟨tcoa₂, zthr, ht₂, hz⟩ w sz vz
    let theta₁ := thetaH (max zthr (|vz| * tcoa₁)) sz vz (-1)
    i₁.Nonempty ∧ theta₁ ≤ w.start → i₁.entry - i₂.entry = 0 := by
  intro i₁ i₂ theta₁ ⟨hnn₁, hth₁⟩
  have hnn₂ := (vertical_entry_tcoa_ge_0 tcoa₁ tcoa₂ zthr ht₁ ht₂ hz hle w sz vz hnn₁).1
  have h1 := vertical_interval_nonempty_nonzero hv hnn₁
  have h2 := vertical_interval_nonempty_nonzero hv hnn₂
  have hce := coalt_entry_le tcoa₁ tcoa₂ zthr ht₁ ht₂ hz hle sz vz hv
  rw [h1.2.1, h2.2.1]
  have hth₂ : (coaltEntryExit ⟨tcoa₂, zthr, ht₂, hz⟩ sz vz).1 ≤ w.start := le_trans hce hth₁
  dsimp only [coaltEntryExit] at hth₂ ⊢
  rw [max_eq_left hth₁, max_eq_left hth₂]
  ring

/-- Port of PVS `vertical_WCV_props.vertical_entry_tcoa_leq_b`. -/
theorem vertical_entry_tcoa_leq_b (tcoa₁ tcoa₂ zthr : ℝ)
    (ht₁ : 0 ≤ tcoa₁) (ht₂ : 0 ≤ tcoa₂) (hz : 0 < zthr) (hle : tcoa₁ ≤ tcoa₂)
    (w : Lookahead) (sz vz : ℝ) (hv : vz ≠ 0) :
    let i₁ := verticalInterval ⟨tcoa₁, zthr, ht₁, hz⟩ w sz vz
    let i₂ := verticalInterval ⟨tcoa₂, zthr, ht₂, hz⟩ w sz vz
    let theta₁ := thetaH (max zthr (|vz| * tcoa₁)) sz vz (-1)
    let theta₂ := thetaH (max zthr (|vz| * tcoa₂)) sz vz (-1)
    i₁.Nonempty ∧ w.start < theta₂ → i₁.entry - i₂.entry = theta₁ - theta₂ := by
  intro i₁ i₂ theta₁ theta₂ ⟨hnn₁, hth₂⟩
  have hnn₂ := (vertical_entry_tcoa_ge_0 tcoa₁ tcoa₂ zthr ht₁ ht₂ hz hle w sz vz hnn₁).1
  have h1 := vertical_interval_nonempty_nonzero hv hnn₁
  have h2 := vertical_interval_nonempty_nonzero hv hnn₂
  have hce := coalt_entry_le tcoa₁ tcoa₂ zthr ht₁ ht₂ hz hle sz vz hv
  rw [h1.2.1, h2.2.1]
  dsimp only [coaltEntryExit] at hce ⊢
  have hth₁ : w.start ≤ theta₁ := le_trans hth₂.le hce
  rw [max_eq_right hth₁, max_eq_right hth₂.le]

/-- Port of PVS `vertical_WCV_props.vertical_entry_tcoa_leq_c`. -/
theorem vertical_entry_tcoa_leq_c (tcoa₁ tcoa₂ zthr : ℝ)
    (ht₁ : 0 ≤ tcoa₁) (ht₂ : 0 ≤ tcoa₂) (hz : 0 < zthr) (hle : tcoa₁ ≤ tcoa₂)
    (w : Lookahead) (sz vz : ℝ) (hv : vz ≠ 0) :
    let i₁ := verticalInterval ⟨tcoa₁, zthr, ht₁, hz⟩ w sz vz
    let i₂ := verticalInterval ⟨tcoa₂, zthr, ht₂, hz⟩ w sz vz
    let theta₁ := thetaH (max zthr (|vz| * tcoa₁)) sz vz (-1)
    let theta₂ := thetaH (max zthr (|vz| * tcoa₂)) sz vz (-1)
    i₁.Nonempty ∧ theta₂ ≤ w.start ∧ w.start < theta₁ →
      i₁.entry - i₂.entry = theta₁ - w.start := by
  intro i₁ i₂ theta₁ theta₂ ⟨hnn₁, hth₂, hth₁⟩
  have hnn₂ := (vertical_entry_tcoa_ge_0 tcoa₁ tcoa₂ zthr ht₁ ht₂ hz hle w sz vz hnn₁).1
  have h1 := vertical_interval_nonempty_nonzero hv hnn₁
  have h2 := vertical_interval_nonempty_nonzero hv hnn₂
  rw [h1.2.1, h2.2.1]
  dsimp only [coaltEntryExit]
  rw [max_eq_right hth₁.le, max_eq_left hth₂]

/-- Port of PVS `vertical_WCV_props.vertical_entry_tcoa_leq`. -/
theorem vertical_entry_tcoa_leq (tcoa₁ tcoa₂ zthr : ℝ)
    (ht₁ : 0 ≤ tcoa₁) (ht₂ : 0 ≤ tcoa₂) (hz : 0 < zthr) (hle : tcoa₁ ≤ tcoa₂)
    (w : Lookahead) (sz vz : ℝ) :
    let i₁ := verticalInterval ⟨tcoa₁, zthr, ht₁, hz⟩ w sz vz
    let i₂ := verticalInterval ⟨tcoa₂, zthr, ht₂, hz⟩ w sz vz
    let delta := i₁.entry - i₂.entry
    i₁.Nonempty →
      0 ≤ delta ∧
      delta ≤ if vz = 0 then 0
        else (max zthr (|vz| * tcoa₂) - max zthr (|vz| * tcoa₁)) / |vz| := by
  intro i₁ i₂ delta hnn₁
  have hge := (vertical_entry_tcoa_ge_0 tcoa₁ tcoa₂ zthr ht₁ ht₂ hz hle w sz vz hnn₁).2
  refine ⟨hge, ?_⟩
  by_cases hv : vz = 0
  · rw [ite_eq_left hv]
    have h0 := vertical_entry_tcoa_vz_eq_0 tcoa₁ tcoa₂ zthr ht₁ ht₂ hz hle w sz vz ⟨hnn₁, hv⟩
    linarith
  · rw [ite_eq_right hv]
    have hsub := Theta_H_sub2 (max zthr (|vz| * tcoa₁)) (max zthr (|vz| * tcoa₂)) sz vz hv
    set theta₁ := thetaH (max zthr (|vz| * tcoa₁)) sz vz (-1)
    set theta₂ := thetaH (max zthr (|vz| * tcoa₂)) sz vz (-1)
    by_cases ha : theta₁ ≤ w.start
    · have h0 := vertical_entry_tcoa_leq_a tcoa₁ tcoa₂ zthr ht₁ ht₂ hz hle w sz vz hv ⟨hnn₁, ha⟩
      have hmax : max zthr (|vz| * tcoa₁) ≤ max zthr (|vz| * tcoa₂) :=
        max_le_max_left zthr (mul_le_mul_of_nonneg_left hle (abs_nonneg vz))
      have hnn : 0 ≤ (max zthr (|vz| * tcoa₂) - max zthr (|vz| * tcoa₁)) / |vz| :=
        div_nonneg (by linarith) (abs_nonneg vz)
      linarith
    · by_cases hb : w.start < theta₂
      · have heq := vertical_entry_tcoa_leq_b tcoa₁ tcoa₂ zthr ht₁ ht₂ hz hle w sz vz hv ⟨hnn₁, hb⟩
        linarith
      · have heq := vertical_entry_tcoa_leq_c tcoa₁ tcoa₂ zthr ht₁ ht₂ hz hle w sz vz hv
          ⟨hnn₁, le_of_not_gt hb, lt_of_not_ge ha⟩
        linarith

end Daidalus

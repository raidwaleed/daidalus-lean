module

public import Daidalus.WellClear
public import Daidalus.VerticalProps

@[expose] public section

/-!
# Three-dimensional `WCV` threshold sensitivity properties

Independent translation of all three named lemmas in NASA DAIDALUS
`PVS/WellClear/WCV_props.pvs`. See `SOURCE_MAP.md` and `NOTICE.md`.
-/

namespace Daidalus

/-- Port of PVS `WCV_props.wcv_entry_tcoa_nonempty`. -/
theorem wcv_entry_tcoa_nonempty (hp : HorizontalThresholds) (tcoa₁ tcoa₂ zthr : ℝ)
    (ht₁ : 0 ≤ tcoa₁) (ht₂ : 0 ≤ tcoa₂) (hz : 0 < zthr) (hle : tcoa₁ ≤ tcoa₂)
    (f : TimeVariable) (hi : HorizontalInterval) (hc : horizontalIntervalCorrect hp f hi)
    (w : Lookahead) (s v : Vec3) :
    let p₁ : WellClearThresholds := ⟨hp, ⟨tcoa₁, zthr, ht₁, hz⟩⟩
    let p₂ : WellClearThresholds := ⟨hp, ⟨tcoa₂, zthr, ht₂, hz⟩⟩
    let i₁ := WCVInterval p₁ f hi w s v
    let i₂ := WCVInterval p₂ f hi w s v
    i₁.Nonempty →
      i₂.Nonempty ∧
      0 ≤ i₂.entry ∧
      (verticalInterval p₁.vertical w s.2 v.2).Nonempty ∧
      0 ≤ i₁.entry - i₂.entry := by
  intro p₁ p₂ i₁ i₂ hnn₁
  have hw₁ : WCV p₁ f (s + i₁.entry • v) v :=
    (WCV_interval_correct p₁ f hi hc w s v i₁.entry i₁.entry_bounds).mpr ⟨le_rfl, hnn₁⟩
  have hv_mem₁ : (verticalInterval p₁.vertical w s.2 v.2).Mem i₁.entry :=
    (WCV_at_vertical_interval p₁ f w s v i₁.entry i₁.entry_bounds).mp hw₁ |>.2
  have hv_nn₁ : (verticalInterval p₁.vertical w s.2 v.2).Nonempty :=
    le_trans hv_mem₁.1 hv_mem₁.2
  have hw₂ : WCV p₂ f (s + i₁.entry • v) v := by
    refine ⟨hw₁.1, ?_⟩
    rcases hw₁.2 with h | ⟨h1, h2⟩
    · exact Or.inl h
    · exact Or.inr ⟨h1, le_trans h2 hle⟩
  have hmem₂ : i₂.Mem i₁.entry :=
    (WCV_interval_correct p₂ f hi hc w s v i₁.entry i₁.entry_bounds).mp hw₂
  have hnn₂ : i₂.Nonempty := le_trans hmem₂.1 hmem₂.2
  have hnonneg : 0 ≤ i₂.entry := le_trans w.start_nonneg i₂.entry_bounds.1
  exact ⟨hnn₂, hnonneg, hv_nn₁, by linarith [hmem₂.1]⟩

/-- Port of PVS `WCV_props.wcv_entry_tcoa_leq_lem`. -/
theorem wcv_entry_tcoa_leq_lem (hp : HorizontalThresholds) (tcoa₁ tcoa₂ zthr : ℝ)
    (ht₁ : 0 ≤ tcoa₁) (ht₂ : 0 ≤ tcoa₂) (hz : 0 < zthr) (hle : tcoa₁ ≤ tcoa₂)
    (f : TimeVariable) (hi : HorizontalInterval) (hc : horizontalIntervalCorrect hp f hi)
    (w : Lookahead) (s v : Vec3) :
    let p₁ : WellClearThresholds := ⟨hp, ⟨tcoa₁, zthr, ht₁, hz⟩⟩
    let p₂ : WellClearThresholds := ⟨hp, ⟨tcoa₂, zthr, ht₂, hz⟩⟩
    let i₁ := WCVInterval p₁ f hi w s v
    let i₂ := WCVInterval p₂ f hi w s v
    let delta := i₁.entry - i₂.entry
    i₁.Nonempty ∧ i₂.Nonempty ∧ 0 ≤ i₂.entry ∧
      (verticalInterval p₁.vertical w s.2 v.2).Nonempty ∧ 0 ≤ delta →
      delta ≤ if v.2 = 0 then 0
        else (max zthr (|v.2| * tcoa₂) - max zthr (|v.2| * tcoa₁)) / |v.2| := by
  intro p₁ p₂ i₁ i₂ delta ⟨hnn₁, hnn₂, _, hv_nn₁, hdelta_nn⟩
  set v₁ := verticalInterval p₁.vertical w s.2 v.2
  set v₂ := verticalInterval p₂.vertical w s.2 v.2
  have hv_bound := vertical_entry_tcoa_leq tcoa₁ tcoa₂ zthr ht₁ ht₂ hz hle w s.2 v.2 hv_nn₁
  have hw₁ : WCV p₁ f (s + i₁.entry • v) v :=
    (WCV_interval_correct p₁ f hi hc w s v i₁.entry i₁.entry_bounds).mpr ⟨le_rfl, hnn₁⟩
  have hw₂ : WCV p₂ f (s + i₂.entry • v) v :=
    (WCV_interval_correct p₂ f hi hc w s v i₂.entry i₂.entry_bounds).mpr ⟨le_rfl, hnn₂⟩
  have h1 := (WCV_at_vertical_interval p₁ f w s v i₁.entry i₁.entry_bounds).mp hw₁
  have h2 := (WCV_at_vertical_interval p₂ f w s v i₂.entry i₂.entry_bounds).mp hw₂
  by_cases hcase : v₁.entry ≤ i₂.entry
  · -- `i₂.entry` is already inside `v₁`, so `WCV p₁` holds at `i₂.entry`, giving `delta = 0`.
    have hv₁_at_2 : v₁.Mem i₂.entry := ⟨hcase, by linarith [h1.2.2, hdelta_nn]⟩
    have hw₁_at_2 : WCV p₁ f (s + i₂.entry • v) v :=
      (WCV_at_vertical_interval p₁ f w s v i₂.entry i₂.entry_bounds).mpr ⟨h2.1, hv₁_at_2⟩
    have hmem₁ := (WCV_interval_correct p₁ f hi hc w s v i₂.entry i₂.entry_bounds).mp hw₁_at_2
    have hzero : delta = 0 := by linarith [hmem₁.1, hdelta_nn]
    linarith [hv_bound.1, hv_bound.2]
  · -- `v₂.entry ≤ i₂.entry < v₁.entry ≤ i₁.entry`; by horizontal convexity, `WCV p₁` holds at `v₁.entry`.
    have hlt : i₂.entry < v₁.entry := lt_of_not_ge hcase
    have hconv := WCV_locally_convex p₂ f ⟨hi, hc⟩
    have hh_at_v₁ : horizontalWCV hp f (s.1 + v₁.entry • v.1) v.1 := by
      by_contra hnh
      have hnw₂ : ¬ WCV p₂ f (s + v₁.entry • v) v := fun hw => hnh hw.1
      have hw₂_at_1 : WCV p₂ f (s + i₁.entry • v) v := by
        refine ⟨hw₁.1, ?_⟩
        rcases hw₁.2 with h | ⟨a, b⟩
        · exact Or.inl h
        · exact Or.inr ⟨a, le_trans b hle⟩
      exact hconv w s v ⟨i₂.entry, v₁.entry, i₁.entry,
        i₂.entry_bounds, v₁.entry_bounds, i₁.entry_bounds,
        hlt.le, h1.2.1, hw₂, hnw₂, hw₂_at_1⟩
    have hw₁_at_v₁ : WCV p₁ f (s + v₁.entry • v) v :=
      (WCV_at_vertical_interval p₁ f w s v v₁.entry v₁.entry_bounds).mpr ⟨hh_at_v₁, le_rfl, hv_nn₁⟩
    have hmem₁ := (WCV_interval_correct p₁ f hi hc w s v v₁.entry v₁.entry_bounds).mp hw₁_at_v₁
    have hdelta_le : delta ≤ v₁.entry - v₂.entry := by linarith [hmem₁.1, h2.2.1]
    exact le_trans hdelta_le hv_bound.2

/-- Port of PVS `WCV_props.wcv_entry_tcoa_leq`. -/
theorem wcv_entry_tcoa_leq (hp : HorizontalThresholds) (tcoa₁ tcoa₂ zthr : ℝ)
    (ht₁ : 0 ≤ tcoa₁) (ht₂ : 0 ≤ tcoa₂) (hz : 0 < zthr) (hle : tcoa₁ ≤ tcoa₂)
    (f : TimeVariable) (hi : HorizontalInterval) (hc : horizontalIntervalCorrect hp f hi)
    (w : Lookahead) (s v : Vec3) :
    let p₁ : WellClearThresholds := ⟨hp, ⟨tcoa₁, zthr, ht₁, hz⟩⟩
    let p₂ : WellClearThresholds := ⟨hp, ⟨tcoa₂, zthr, ht₂, hz⟩⟩
    let i₁ := WCVInterval p₁ f hi w s v
    let i₂ := WCVInterval p₂ f hi w s v
    i₁.Nonempty →
      i₁.entry - i₂.entry ≤ if v.2 = 0 then 0
        else (max zthr (|v.2| * tcoa₂) - max zthr (|v.2| * tcoa₁)) / |v.2| := by
  intro p₁ p₂ i₁ i₂ hnn₁
  have hne := wcv_entry_tcoa_nonempty hp tcoa₁ tcoa₂ zthr ht₁ ht₂ hz hle f hi hc w s v hnn₁
  exact wcv_entry_tcoa_leq_lem hp tcoa₁ tcoa₂ zthr ht₁ ht₂ hz hle f hi hc w s v
    ⟨hnn₁, hne.1, hne.2.1, hne.2.2.1, hne.2.2.2⟩

end Daidalus

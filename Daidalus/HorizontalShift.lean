module

public import Daidalus.HorizontalInterval

@[expose] public section

/-!
# Horizontal interval shift and persistence properties

Independent translation of the five remaining named lemmas in NASA DAIDALUS
`PVS/WellClear/horizontal_WCV.pvs` (`horizontal_decreasing`, `horizontal_shift`,
`horizontal_correct_shift`, `horizontal_correct_shift2`, `horizontal_correct_exit_shift`),
completing 100% of `horizontal_WCV.pvs`. See `SOURCE_MAP.md` and `NOTICE.md`.
-/

namespace Daidalus

open scoped Classical

theorem vec2_advance_add (s v : Vec2) (t₁ t₂ : ℝ) :
    (s + t₁ • v) + t₂ • v = s + (t₁ + t₂) • v := by
  ext <;> simp [smul_eq_mul] <;> ring

/-- Port of PVS `horizontal_WCV.horizontal_decreasing`. -/
theorem horizontal_decreasing (p : HorizontalThresholds) (f : TimeVariable)
    (hi : HorizontalInterval) (hs : horizontalIntervalSound p f hi)
    (T : PositiveHorizon) (t : ℝ) (ht : 0 ≤ t ∧ t ≤ T.val)
    (Tt : PositiveHorizon) (hTt : T.val - t ≤ Tt.val) (s v : Vec2)
    (hpre : (hi T s v).Nonempty ∧ t ≤ (hi T s v).entry) :
    (hi Tt (s + t • v) v).Nonempty ∧
      (hi Tt (s + t • v) v).entry ≤ (hi T s v).entry := by
  have h1 := hs T s v
  have h2 := hs Tt (s + t • v) v
  set e := (hi T s v).entry
  have he_bounds : 0 ≤ e ∧ e ≤ T.val := (hi T s v).entry_bounds
  have hw_e : horizontalWCV p f (s + e • v) v :=
    (h1.1 hpre.1 e he_bounds).2 (Or.inl rfl)
  have hdiff_bounds : 0 ≤ e - t ∧ e - t ≤ Tt.val :=
    ⟨by linarith [hpre.2], by linarith [he_bounds.2, hTt]⟩
  have hw_shift : horizontalWCV p f ((s + t • v) + (e - t) • v) v := by
    rw [vec2_advance_add]
    have hadd : t + (e - t) = e := by ring
    rw [hadd]
    exact hw_e
  have hnn2 : (hi Tt (s + t • v) v).Nonempty := h2.2 ⟨e - t, hdiff_bounds, hw_shift⟩
  refine ⟨hnn2, ?_⟩
  by_contra hlt
  have hlt' : e < (hi Tt (s + t • v) v).entry := lt_of_not_ge hlt
  have hout : e - t < (hi Tt (s + t • v) v).entry ∨
      (hi Tt (s + t • v) v).exit < e - t := Or.inl (by linarith [ht.1])
  exact (h2.1 hnn2 (e - t) hdiff_bounds).1 hout hw_shift

/-- Port of PVS `horizontal_WCV.horizontal_shift`. -/
theorem horizontal_shift (p : HorizontalThresholds) (f : TimeVariable)
    (hi : HorizontalInterval) (hs : horizontalIntervalSound p f hi)
    (T : PositiveHorizon) (t₁ t₂ : ℝ)
    (ht₁ : 0 ≤ t₁ ∧ t₁ ≤ T.val) (ht₂ : 0 ≤ t₂ ∧ t₂ ≤ T.val) (hlt : t₁ < t₂)
    (s v : Vec2) :
    let d : PositiveHorizon := ⟨t₂ - t₁, sub_pos.mpr hlt⟩
    let interval := hi T s v
    let interval_t := hi d (s + t₁ • v) v
    interval.Nonempty ∧ interval_t.Nonempty ∧ t₁ ≤ interval.entry →
      interval.entry = t₁ + interval_t.entry := by
  intro d interval interval_t ⟨hnn, hnn_t, hle⟩
  have h1 := hs T s v
  have h2 := hs d (s + t₁ • v) v
  have hte_bounds : 0 ≤ interval_t.entry ∧ interval_t.entry ≤ t₂ - t₁ :=
    interval_t.entry_bounds
  have hw_t : horizontalWCV p f ((s + t₁ • v) + interval_t.entry • v) v :=
    (h2.1 hnn_t interval_t.entry hte_bounds).2 (Or.inl rfl)
  rw [vec2_advance_add] at hw_t
  have hsum_bounds : 0 ≤ t₁ + interval_t.entry ∧ t₁ + interval_t.entry ≤ T.val :=
    ⟨by linarith [ht₁.1, hte_bounds.1], by linarith [ht₂.2, hte_bounds.2]⟩
  have hle1 : interval.entry ≤ t₁ + interval_t.entry := by
    by_contra hgt
    have hout : t₁ + interval_t.entry < interval.entry ∨
        interval.exit < t₁ + interval_t.entry := Or.inl (lt_of_not_ge hgt)
    exact (h1.1 hnn (t₁ + interval_t.entry) hsum_bounds).1 hout hw_t
  have hle2 : t₁ + interval_t.entry ≤ interval.entry := by
    by_contra hgt
    have he_lt : interval.entry < t₁ + interval_t.entry := lt_of_not_ge hgt
    have he_bounds : 0 ≤ interval.entry ∧ interval.entry ≤ T.val := interval.entry_bounds
    have hw_e : horizontalWCV p f (s + interval.entry • v) v :=
      (h1.1 hnn interval.entry he_bounds).2 (Or.inl rfl)
    have hdiff_bounds : 0 ≤ interval.entry - t₁ ∧ interval.entry - t₁ ≤ t₂ - t₁ :=
      ⟨by linarith, by linarith [hte_bounds.2]⟩
    have hw_shift : horizontalWCV p f ((s + t₁ • v) + (interval.entry - t₁) • v) v := by
      rw [vec2_advance_add]
      have hadd : t₁ + (interval.entry - t₁) = interval.entry := by ring
      rw [hadd]
      exact hw_e
    have hout : interval.entry - t₁ < interval_t.entry ∨
        interval_t.exit < interval.entry - t₁ := Or.inl (by linarith)
    exact (h2.1 hnn_t (interval.entry - t₁) hdiff_bounds).1 hout hw_shift
  exact le_antisymm hle1 hle2

/-- Port of PVS `horizontal_WCV.horizontal_correct_shift`. -/
theorem horizontal_correct_shift (p : HorizontalThresholds) (f : TimeVariable)
    (hi : HorizontalInterval) (hc : horizontalIntervalCorrect p f hi)
    (T : PositiveHorizon) (t₁ t₂ : ℝ)
    (ht₁ : 0 ≤ t₁ ∧ t₁ ≤ T.val) (ht₂ : 0 ≤ t₂ ∧ t₂ ≤ T.val) (hlt : t₁ < t₂)
    (s v : Vec2) :
    let d : PositiveHorizon := ⟨t₂ - t₁, sub_pos.mpr hlt⟩
    let interval := hi T s v
    let interval_t := hi d (s + t₁ • v) v
    interval.Nonempty ∧ interval_t.Nonempty →
      interval_t.entry = max (interval.entry - t₁) 0 := by
  intro d interval interval_t ⟨hnn, hnn_t⟩
  have hte_bounds : 0 ≤ interval_t.entry ∧ interval_t.entry ≤ t₂ - t₁ :=
    interval_t.entry_bounds
  have hw_t : horizontalWCV p f (s + (t₁ + interval_t.entry) • v) v := by
    rw [← vec2_advance_add]
    exact (hc d (s + t₁ • v) v interval_t.entry hte_bounds).mpr ⟨le_rfl, hnn_t⟩
  have hsum_bounds : 0 ≤ t₁ + interval_t.entry ∧ t₁ + interval_t.entry ≤ T.val :=
    ⟨by linarith [ht₁.1, hte_bounds.1], by linarith [ht₂.2, hte_bounds.2]⟩
  have hmem_sum : interval.Mem (t₁ + interval_t.entry) :=
    (hc T s v (t₁ + interval_t.entry) hsum_bounds).mp hw_t
  have hge : max (interval.entry - t₁) 0 ≤ interval_t.entry :=
    max_le (by linarith [hmem_sum.1]) hte_bounds.1
  have hle : interval_t.entry ≤ max (interval.entry - t₁) 0 := by
    set m := max (interval.entry - t₁) 0
    have hm_bounds : 0 ≤ m ∧ m ≤ t₂ - t₁ :=
      ⟨le_max_right _ _, le_trans hge hte_bounds.2⟩
    have htm_bounds : 0 ≤ t₁ + m ∧ t₁ + m ≤ T.val :=
      ⟨by linarith [ht₁.1, hm_bounds.1], by linarith [ht₂.2, hm_bounds.2]⟩
    have hm_mem : interval.Mem (t₁ + m) :=
      ⟨by linarith [le_max_left (interval.entry - t₁) 0],
       by linarith [hmem_sum.2]⟩
    have hw_m : horizontalWCV p f ((s + t₁ • v) + m • v) v := by
      rw [vec2_advance_add]
      exact (hc T s v (t₁ + m) htm_bounds).mpr hm_mem
    exact ((hc d (s + t₁ • v) v m hm_bounds).mp hw_m).1
  exact le_antisymm hle hge

/-- Port of PVS `horizontal_WCV.horizontal_correct_shift2`. -/
theorem horizontal_correct_shift2 (p : HorizontalThresholds) (f : TimeVariable)
    (hi : HorizontalInterval) (hc : horizontalIntervalCorrect p f hi)
    (T : PositiveHorizon) (t₁ t₂ : ℝ)
    (ht₁ : 0 ≤ t₁ ∧ t₁ ≤ T.val) (ht₂ : 0 ≤ t₂ ∧ t₂ ≤ T.val) (hlt : t₁ < t₂)
    (s v : Vec2) :
    let d : PositiveHorizon := ⟨t₂ - t₁, sub_pos.mpr hlt⟩
    let interval := hi T s v
    let interval_t := hi d (s + t₁ • v) v
    interval.Nonempty ∧ interval_t.Nonempty →
      interval_t.entry =
        if horizontalWCV p f (s + t₁ • v) v then 0 else interval.entry - t₁ := by
  classical
  intro d interval interval_t hnn
  have hshift := horizontal_correct_shift p f hi hc T t₁ t₂ ht₁ ht₂ hlt s v hnn
  rw [hshift]
  by_cases hw : horizontalWCV p f (s + t₁ • v) v
  · rw [ite_eq_left hw]
    have hmem := (hc T s v t₁ ht₁).mp hw
    exact max_eq_right (by linarith [hmem.1])
  · rw [ite_eq_right hw]
    have hte_bounds : 0 ≤ interval_t.entry ∧ interval_t.entry ≤ t₂ - t₁ :=
      interval_t.entry_bounds
    have hw_t : horizontalWCV p f (s + (t₁ + interval_t.entry) • v) v := by
      rw [← vec2_advance_add]
      exact (hc d (s + t₁ • v) v interval_t.entry hte_bounds).mpr ⟨le_rfl, hnn.2⟩
    have hsum_bounds : 0 ≤ t₁ + interval_t.entry ∧ t₁ + interval_t.entry ≤ T.val :=
      ⟨by linarith [ht₁.1, hte_bounds.1], by linarith [ht₂.2, hte_bounds.2]⟩
    have hmem_sum := (hc T s v (t₁ + interval_t.entry) hsum_bounds).mp hw_t
    have hgt : t₁ < interval.entry := by
      by_contra hle
      have hmem₁ : interval.Mem t₁ :=
        ⟨le_of_not_gt hle, by linarith [hte_bounds.1, hmem_sum.2]⟩
      exact hw ((hc T s v t₁ ht₁).mpr hmem₁)
    exact max_eq_left (by linarith)

/-- Port of PVS `horizontal_WCV.horizontal_correct_exit_shift`. -/
theorem horizontal_correct_exit_shift (p : HorizontalThresholds) (f : TimeVariable)
    (hi : HorizontalInterval) (hc : horizontalIntervalCorrect p f hi)
    (T : PositiveHorizon) (t₁ t₂ : ℝ)
    (ht₁ : 0 ≤ t₁ ∧ t₁ ≤ T.val) (ht₂ : 0 ≤ t₂ ∧ t₂ ≤ T.val) (hlt : t₁ < t₂)
    (s v : Vec2) :
    let d : PositiveHorizon := ⟨t₂ - t₁, sub_pos.mpr hlt⟩
    let interval := hi T s v
    let interval_t := hi d (s + t₁ • v) v
    interval.Nonempty ∧ interval_t.Nonempty →
      interval_t.exit =
        if horizontalWCV p f (s + t₂ • v) v then t₂ - t₁ else interval.exit - t₁ := by
  classical
  intro d interval interval_t ⟨hnn, hnn_t⟩
  have htx_bounds : 0 ≤ interval_t.exit ∧ interval_t.exit ≤ t₂ - t₁ :=
    interval_t.exit_bounds
  have hw_x : horizontalWCV p f (s + (t₁ + interval_t.exit) • v) v := by
    rw [← vec2_advance_add]
    exact (hc d (s + t₁ • v) v interval_t.exit htx_bounds).mpr ⟨hnn_t, le_rfl⟩
  have hsum_bounds : 0 ≤ t₁ + interval_t.exit ∧ t₁ + interval_t.exit ≤ T.val :=
    ⟨by linarith [ht₁.1, htx_bounds.1], by linarith [ht₂.2, htx_bounds.2]⟩
  have hmem_sum : interval.Mem (t₁ + interval_t.exit) :=
    (hc T s v (t₁ + interval_t.exit) hsum_bounds).mp hw_x
  by_cases hw₂ : horizontalWCV p f (s + t₂ • v) v
  · rw [ite_eq_left hw₂]
    have hshift : horizontalWCV p f ((s + t₁ • v) + (t₂ - t₁) • v) v := by
      rw [vec2_advance_add]
      have hadd : t₁ + (t₂ - t₁) = t₂ := by ring
      rw [hadd]
      exact hw₂
    have hmem_top := (hc d (s + t₁ • v) v (t₂ - t₁) ⟨by linarith, le_rfl⟩).mp hshift
    exact le_antisymm htx_bounds.2 hmem_top.2
  · rw [ite_eq_right hw₂]
    have hlt_exit : interval.exit < t₂ := by
      by_contra hge
      have hmem₂ : interval.Mem t₂ :=
        ⟨by linarith [hmem_sum.1, htx_bounds.2], le_of_not_gt hge⟩
      exact hw₂ ((hc T s v t₂ ht₂).mpr hmem₂)
    have hle1 : interval_t.exit ≤ interval.exit - t₁ := by linarith [hmem_sum.2]
    have hdiff_bounds : 0 ≤ interval.exit - t₁ ∧ interval.exit - t₁ ≤ t₂ - t₁ :=
      ⟨by linarith [htx_bounds.1], by linarith⟩
    have hw_ex : horizontalWCV p f ((s + t₁ • v) + (interval.exit - t₁) • v) v := by
      rw [vec2_advance_add]
      have hadd : t₁ + (interval.exit - t₁) = interval.exit := by ring
      rw [hadd]
      exact (hc T s v interval.exit interval.exit_bounds).mpr ⟨hnn, le_rfl⟩
    have hle2 : interval.exit - t₁ ≤ interval_t.exit :=
      ((hc d (s + t₁ • v) v (interval.exit - t₁) hdiff_bounds).mp hw_ex).2
    exact le_antisymm hle1 hle2

end Daidalus

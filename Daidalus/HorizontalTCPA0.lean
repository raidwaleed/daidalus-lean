module

public import Daidalus.HorizontalInterval

@[expose] public section

/-!
# The general `horizontal_WCV_tcpa0` detector

Independent translation of NASA DAIDALUS `horizontal_WCV_tcpa0.pvs` with all three
theory parameters kept separate: `TCPA : nnreal`, `DMOD : posreal` (distance threshold)
and `HMD : posreal` (miss-distance threshold). The equal-threshold specialization
`DMOD = HMD = DTHR` used by `horizontal_WCV_tcpa.pvs` is `horizontalWCVTCPA0` in
`Daidalus/Horizontal.lean`; `horizontal_WCV_tcpa0_general_eq_specialized` below links the two.
The distance-`DMOD` functions `Delta[DMOD]` and `Theta_D[DMOD]` are `horizontalDelta` and `thetaD`
at the thresholds `HorizontalTCPA0Params.toThresholds`. See `SOURCE_MAP.md` and `NOTICE.md`.
-/

namespace Daidalus

/-- The theory parameters of PVS `horizontal_WCV_tcpa0[TCPA:nnreal,DMOD,HMD:posreal]`. -/
structure HorizontalTCPA0Params where
  tcpa : ℝ
  dmod : ℝ
  hmd : ℝ
  tcpa_nonneg : 0 ≤ tcpa
  dmod_pos : 0 < dmod
  hmd_pos : 0 < hmd

namespace HorizontalTCPA0Params

/-- The thresholds `(TCPA, DMOD)` used by `Delta[DMOD]` and `Theta_D[DMOD]`. -/
def toThresholds (q : HorizontalTCPA0Params) : HorizontalThresholds :=
  ⟨q.tcpa, q.dmod, q.tcpa_nonneg, q.dmod_pos⟩

/-- Equal-threshold parameters `DMOD = HMD = DTHR`, `TCPA = TTHR`. -/
def ofThresholds (p : HorizontalThresholds) : HorizontalTCPA0Params :=
  ⟨p.time, p.distance, p.distance, p.time_nonneg, p.distance_pos, p.distance_pos⟩

@[simp] theorem toThresholds_time (q : HorizontalTCPA0Params) : q.toThresholds.time = q.tcpa := rfl

@[simp] theorem toThresholds_distance (q : HorizontalTCPA0Params) :
    q.toThresholds.distance = q.dmod := rfl

@[simp] theorem ofThresholds_toThresholds (p : HorizontalThresholds) :
    (ofThresholds p).toThresholds = p := rfl

end HorizontalTCPA0Params

/-- PVS `horizontal_WCV_tcpa0`: not well clear if inside `DMOD`, or converging with
closest-approach miss distance at most `HMD` and time to closest approach at most `TCPA`. -/
def horizontalWCVTCPA0General (q : HorizontalTCPA0Params) (s v : Vec2) : Prop :=
  sqNorm s ≤ q.dmod ^ 2 ∨
    (sqNorm v ≠ 0 ∧ sqNorm (s + horizontalTCA s v • v) ≤ q.hmd ^ 2 ∧
      dot s v ≤ 0 ∧ horizontalTCA s v ≤ q.tcpa)

/-- Literal endpoint translation of `horizontal_WCV_tcpa0_interval`, branch for branch
in the PVS order. `Theta_D[DMOD]` and `Delta[DMOD]` are taken at `q.toThresholds`. -/
noncomputable def horizontalTCPA0GeneralRawInterval (q : HorizontalTCPA0Params) (T : ℝ)
    (s v : Vec2) : ℝ × ℝ :=
  if sqNorm v = 0 ∧ sqNorm s ≤ q.dmod ^ 2 then (0, T)
  else if sqNorm v = 0 then (T, 0)
  else if sqNorm s ≤ q.dmod ^ 2 then (0, min T (thetaD q.toThresholds s v 1))
  else if 0 < dot s v then (T, 0)
  else if q.hmd ^ 2 < sqNorm (s + horizontalTCA s v • v) ∧
      sqNorm (s + horizontalTCA s v • v) ≤ q.dmod ^ 2 ∧
      thetaD q.toThresholds s v (-1) ≤ T then
    (min T (max 0 (thetaD q.toThresholds s v (-1))), min T (thetaD q.toThresholds s v 1))
  else if q.hmd ^ 2 < sqNorm (s + horizontalTCA s v • v) ∧
      sqNorm (s + horizontalTCA s v • v) ≤ q.dmod ^ 2 then (T, 0)
  else if q.hmd ^ 2 < sqNorm (s + horizontalTCA s v • v) then (T, 0)
  else if horizontalDelta q.toThresholds s v < 0 ∧ T < horizontalTCA s v - q.tcpa then (T, 0)
  else if horizontalDelta q.toThresholds s v < 0 then
    (max 0 (horizontalTCA s v - q.tcpa), min T (horizontalTCA s v))
  else if T < min (thetaD q.toThresholds s v (-1)) (horizontalTCA s v - q.tcpa) then (T, 0)
  else (max 0 (min (thetaD q.toThresholds s v (-1)) (horizontalTCA s v - q.tcpa)),
    min T (thetaD q.toThresholds s v 1))

/-- Advancing the state by `t` in the general predicate, for nonzero velocity. -/
private theorem wcv_advance (q : HorizontalTCPA0Params) (s v : Vec2) (t : ℝ) (hv : v ≠ 0) :
    horizontalWCVTCPA0General q (s + t • v) v ↔
      (0 ≤ horizontalDelta q.toThresholds s v ∧ thetaD q.toThresholds s v (-1) ≤ t ∧
        t ≤ thetaD q.toThresholds s v 1) ∨
      (sqNorm (s + horizontalTCA s v • v) ≤ q.hmd ^ 2 ∧ t ≤ horizontalTCA s v ∧
        horizontalTCA s v - q.tcpa ≤ t) := by
  have h1 : sqNorm (s + t • v) ≤ q.dmod ^ 2 ↔
      0 ≤ horizontalDelta q.toThresholds s v ∧ thetaD q.toThresholds s v (-1) ≤ t ∧
        t ≤ thetaD q.toThresholds s v 1 := horizontal_proximity_iff q.toThresholds s v t hv
  have ha := sqNorm_pos hv
  have hn : sqNorm v ≠ 0 := ne_of_gt ha
  have hdot : dot (s + t • v) v ≤ 0 ↔ t ≤ horizontalTCA s v := by
    rw [dot_advance]
    have hk := horizontalTCA_mul s v hv
    constructor <;> intro h <;> nlinarith
  unfold horizontalWCVTCPA0General
  rw [h1, closest_point_advance s v t hv, horizontalTCA_advance s v t hv, hdot]
  simp only [hn, ne_eq, not_false_eq_true, true_and]
  have h2 : horizontalTCA s v - t ≤ q.tcpa ↔ horizontalTCA s v - q.tcpa ≤ t := by
    constructor <;> intro h <;> linarith
  rw [h2]

private theorem general_zero_velocity (q : HorizontalTCPA0Params) (s : Vec2) (t : ℝ) :
    horizontalWCVTCPA0General q (s + t • (0 : Vec2)) 0 ↔ sqNorm s ≤ q.dmod ^ 2 := by
  simp [horizontalWCVTCPA0General]

/-- Endpoint bounds and exact membership, shared by the two final theorems. -/
private def Spec (q : HorizontalTCPA0Params) (T : ℝ) (s v : Vec2) (r : ℝ × ℝ) : Prop :=
  ((0 ≤ r.1 ∧ r.1 ≤ T) ∧ (0 ≤ r.2 ∧ r.2 ≤ T)) ∧
    ∀ t : ℝ, (0 ≤ t ∧ t ≤ T) →
      (horizontalWCVTCPA0General q (s + t • v) v ↔ r.1 ≤ t ∧ t ≤ r.2)

private theorem spec_empty (q : HorizontalTCPA0Params) (T : ℝ) (hT : 0 < T) (s v : Vec2)
    (h : ∀ t : ℝ, (0 ≤ t ∧ t ≤ T) → ¬ horizontalWCVTCPA0General q (s + t • v) v) :
    Spec q T s v (T, 0) := by
  refine ⟨⟨⟨hT.le, le_rfl⟩, ⟨le_rfl, hT.le⟩⟩, fun t ht => ?_⟩
  exact iff_of_false (h t ht) (by rintro ⟨h₁, h₂⟩; linarith [ht.2])

private theorem spec_general (q : HorizontalTCPA0Params) (T : ℝ) (hT : 0 < T) (s v : Vec2) :
    Spec q T s v (horizontalTCPA0GeneralRawInterval q T s v) := by
  classical
  by_cases hv : v = 0
  · subst v
    by_cases hs : sqNorm s ≤ q.dmod ^ 2
    · simp only [horizontalTCPA0GeneralRawInterval, sqNorm_zero, true_and, hs, ite_true]
      refine ⟨⟨⟨le_rfl, hT.le⟩, ⟨hT.le, le_rfl⟩⟩, fun t ht => ?_⟩
      rw [general_zero_velocity]
      exact iff_of_true hs ⟨ht.1, ht.2⟩
    · simp only [horizontalTCPA0GeneralRawInterval, sqNorm_zero, true_and, hs, ite_true,
        ite_false]
      exact spec_empty q T hT s 0 (fun t _ => by rw [general_zero_velocity]; exact hs)
  have hn : sqNorm v ≠ 0 := ne_of_gt (sqNorm_pos hv)
  have hk := thetaD_brackets_tca q.toThresholds s v hv
  have hmiss := horizontalDelta_nonneg_iff q.toThresholds s v hv
  have hDelta := horizontalDelta_miss q.toThresholds s v hv
  have ha := sqNorm_pos hv
  simp only [HorizontalTCPA0Params.toThresholds_distance] at hmiss
  by_cases hs : sqNorm s ≤ q.dmod ^ 2
  · -- starting inside the `DMOD` circle
    have hr : horizontalTCPA0GeneralRawInterval q T s v = (0, min T (thetaD q.toThresholds s v 1)) := by
      simp [horizontalTCPA0GeneralRawInterval, hn, hs]
    rw [hr]
    have hzero := (horizontal_proximity_iff q.toThresholds s v 0 hv).mp (by simpa using hs)
    refine ⟨⟨⟨le_rfl, hT.le⟩, ⟨le_min hT.le hzero.2.2, min_le_left _ _⟩⟩, fun t ht => ?_⟩
    rw [wcv_advance q s v t hv]
    change _ ↔ 0 ≤ t ∧ t ≤ min T (thetaD q.toThresholds s v 1)
    rw [le_min_iff]
    constructor
    · rintro (⟨_, _, hhi⟩ | ⟨_, h₂, _⟩)
      · exact ⟨ht.1, ht.2, hhi⟩
      · exact ⟨ht.1, ht.2, le_trans h₂ hk.2⟩
    · rintro ⟨_, _, hhi⟩
      exact Or.inl ⟨hzero.1, le_trans hzero.2.1 ht.1, hhi⟩
  · by_cases hb : 0 < dot s v
    · have hr : horizontalTCPA0GeneralRawInterval q T s v = (T, 0) := by
        simp [horizontalTCPA0GeneralRawInterval, hn, hs, hb]
      rw [hr]
      apply spec_empty q T hT
      intro t ht
      unfold horizontalWCVTCPA0General
      rintro (h | ⟨_, _, hdot, _⟩)
      · rw [sqNorm_advance] at h
        nlinarith [mul_nonneg (by linarith [ht.1] : 0 ≤ 2 * t) hb.le,
          mul_nonneg (sq_nonneg t) (sqNorm_nonneg v)]
      · rw [dot_advance] at hdot
        nlinarith [mul_nonneg ht.1 (sqNorm_nonneg v)]
    · have hb' : dot s v ≤ 0 := le_of_not_gt hb
      have hk0 : 0 ≤ horizontalTCA s v :=
        div_nonneg (neg_nonneg.mpr hb') (sqNorm_nonneg v)
      have hx1 : 0 ≤ thetaD q.toThresholds s v 1 := le_trans hk0 hk.2
      by_cases hm : q.hmd ^ 2 < sqNorm (s + horizontalTCA s v • v)
      · by_cases hmD : sqNorm (s + horizontalTCA s v • v) ≤ q.dmod ^ 2
        · by_cases hT1 : thetaD q.toThresholds s v (-1) ≤ T
          · have hr : horizontalTCPA0GeneralRawInterval q T s v =
                (min T (max 0 (thetaD q.toThresholds s v (-1))),
                  min T (thetaD q.toThresholds s v 1)) := by
              simp [horizontalTCPA0GeneralRawInterval, hn, hs, hb, hm, hmD, hT1]
            rw [hr]
            refine ⟨⟨⟨le_min hT.le (le_max_left _ _), min_le_left _ _⟩,
              ⟨le_min hT.le hx1, min_le_left _ _⟩⟩, fun t ht => ?_⟩
            rw [wcv_advance q s v t hv]
            change _ ↔ min T (max 0 (thetaD q.toThresholds s v (-1))) ≤ t ∧
              t ≤ min T (thetaD q.toThresholds s v 1)
            constructor
            · rintro (⟨_, hlo, hhi⟩ | ⟨h, _⟩)
              · exact ⟨min_le_of_right_le (max_le ht.1 hlo), le_min ht.2 hhi⟩
              · exact absurd h (not_le.mpr hm)
            · rintro ⟨hlo, hhi⟩
              refine Or.inl ⟨hmiss.mpr hmD, ?_, (le_min_iff.mp hhi).2⟩
              rcases min_le_iff.mp hlo with h | h
              · exact le_trans hT1 h
              · exact le_trans (le_max_right _ _) h
          · have hr : horizontalTCPA0GeneralRawInterval q T s v = (T, 0) := by
              simp [horizontalTCPA0GeneralRawInterval, hn, hs, hb, hm, hmD, hT1]
            rw [hr]
            apply spec_empty q T hT
            intro t ht
            rw [wcv_advance q s v t hv]
            rintro (⟨_, hlo, _⟩ | ⟨h, _⟩)
            · exact hT1 (le_trans hlo ht.2)
            · exact absurd h (not_le.mpr hm)
        · have hr : horizontalTCPA0GeneralRawInterval q T s v = (T, 0) := by
            simp [horizontalTCPA0GeneralRawInterval, hn, hs, hb, hm, hmD]
          rw [hr]
          apply spec_empty q T hT
          intro t ht
          rw [wcv_advance q s v t hv]
          rintro (⟨hd, _⟩ | ⟨h, _⟩)
          · exact hmD (hmiss.mp hd)
          · exact absurd h (not_le.mpr hm)
      · have hmH : sqNorm (s + horizontalTCA s v • v) ≤ q.hmd ^ 2 := not_lt.mp hm
        by_cases hΔ : horizontalDelta q.toThresholds s v < 0
        · by_cases hlate : T < horizontalTCA s v - q.tcpa
          · have hr : horizontalTCPA0GeneralRawInterval q T s v = (T, 0) := by
              simp [horizontalTCPA0GeneralRawInterval, hn, hs, hb, hm, hΔ, hlate]
            rw [hr]
            apply spec_empty q T hT
            intro t ht
            rw [wcv_advance q s v t hv]
            rintro (⟨hd, _⟩ | ⟨_, _, h⟩)
            · linarith
            · linarith [ht.2]
          · have hr : horizontalTCPA0GeneralRawInterval q T s v =
                (max 0 (horizontalTCA s v - q.tcpa), min T (horizontalTCA s v)) := by
              simp [horizontalTCPA0GeneralRawInterval, hn, hs, hb, hm, hΔ, hlate]
            rw [hr]
            refine ⟨⟨⟨le_max_left _ _, max_le hT.le (not_lt.mp hlate)⟩,
              ⟨le_min hT.le hk0, min_le_left _ _⟩⟩, fun t ht => ?_⟩
            rw [wcv_advance q s v t hv]
            change _ ↔ max 0 (horizontalTCA s v - q.tcpa) ≤ t ∧ t ≤ min T (horizontalTCA s v)
            constructor
            · rintro (⟨hd, _⟩ | ⟨_, h₂, h₃⟩)
              · linarith
              · exact ⟨max_le ht.1 h₃, le_min ht.2 h₂⟩
            · rintro ⟨hlo, hhi⟩
              exact Or.inr ⟨hmH, (le_min_iff.mp hhi).2, le_trans (le_max_right _ _) hlo⟩
        · have hΔ' : 0 ≤ horizontalDelta q.toThresholds s v := not_lt.mp hΔ
          by_cases hlate : T < min (thetaD q.toThresholds s v (-1)) (horizontalTCA s v - q.tcpa)
          · have hr : horizontalTCPA0GeneralRawInterval q T s v = (T, 0) := by
              simp [horizontalTCPA0GeneralRawInterval, hn, hs, hb, hm, hΔ, hlate]
            rw [hr]
            apply spec_empty q T hT
            intro t ht
            rw [wcv_advance q s v t hv]
            rintro (⟨_, hlo, _⟩ | ⟨_, _, h⟩)
            · exact absurd (lt_of_lt_of_le hlate (le_trans (min_le_left _ _) hlo)) (by linarith [ht.2])
            · exact absurd (lt_of_lt_of_le hlate (le_trans (min_le_right _ _) h)) (by linarith [ht.2])
          · have hr : horizontalTCPA0GeneralRawInterval q T s v =
                (max 0 (min (thetaD q.toThresholds s v (-1)) (horizontalTCA s v - q.tcpa)),
                  min T (thetaD q.toThresholds s v 1)) := by
              simp [horizontalTCPA0GeneralRawInterval, hn, hs, hb, hm, hΔ, hlate]
            rw [hr]
            refine ⟨⟨⟨le_max_left _ _, max_le hT.le (not_lt.mp hlate)⟩,
              ⟨le_min hT.le hx1, min_le_left _ _⟩⟩, fun t ht => ?_⟩
            rw [wcv_advance q s v t hv]
            change _ ↔ max 0 (min (thetaD q.toThresholds s v (-1)) (horizontalTCA s v - q.tcpa)) ≤ t ∧
              t ≤ min T (thetaD q.toThresholds s v 1)
            constructor
            · rintro (⟨_, hlo, hhi⟩ | ⟨_, h₂, h₃⟩)
              · exact ⟨max_le ht.1 (min_le_of_left_le hlo), le_min ht.2 hhi⟩
              · exact ⟨max_le ht.1 (min_le_of_right_le h₃), le_min ht.2 (le_trans h₂ hk.2)⟩
            · rintro ⟨hlo, hhi⟩
              have hlo' := le_trans (le_max_right _ _) hlo
              have hhi' := (le_min_iff.mp hhi).2
              by_cases hc : thetaD q.toThresholds s v (-1) ≤ t
              · exact Or.inl ⟨hΔ', hc, hhi'⟩
              · exact Or.inr ⟨hmH, le_trans (not_le.mp hc).le hk.1,
                  (min_le_iff.mp hlo').resolve_left hc⟩

/-- The subtype obligations of the PVS record type `[# entry, exit : Lookahead[0,T] #]`
for `horizontal_WCV_tcpa0_interval`. -/
theorem horizontal_TCPA0_general_raw_bounds (q : HorizontalTCPA0Params) (T : ℝ) (hT : 0 < T)
    (s v : Vec2) :
    (0 ≤ (horizontalTCPA0GeneralRawInterval q T s v).1 ∧
      (horizontalTCPA0GeneralRawInterval q T s v).1 ≤ T) ∧
    (0 ≤ (horizontalTCPA0GeneralRawInterval q T s v).2 ∧
      (horizontalTCPA0GeneralRawInterval q T s v).2 ≤ T) :=
  (spec_general q T hT s v).1

/-- Typed translation of PVS `horizontal_WCV_tcpa0_interval(T,s,v)`. -/
noncomputable def horizontalTCPA0GeneralInterval (q : HorizontalTCPA0Params)
    (T : PositiveHorizon) (s v : Vec2) : EntryExit (Lookahead.fromZero T) :=
  let r := horizontalTCPA0GeneralRawInterval q T.val s v
  let hb := horizontal_TCPA0_general_raw_bounds q T.val T.property s v
  ⟨r.1, r.2, hb.1, hb.2⟩

/-- Port of PVS `horizontal_WCV_tcpa0_interval_def`:
for every `t` in the closed lookahead `[0,T]`, the general `horizontal_WCV_tcpa0` holds at
`s + t*v` exactly when `t` lies in the closed entry/exit interval. -/
theorem horizontal_WCV_tcpa0_interval_def (q : HorizontalTCPA0Params) (T : PositiveHorizon)
    (s v : Vec2) (t : ℝ) (ht : 0 ≤ t ∧ t ≤ T.val) :
    horizontalWCVTCPA0General q (s + t • v) v ↔ (horizontalTCPA0GeneralInterval q T s v).Mem t :=
  (spec_general q T.val T.property s v).2 t ht

private theorem entryExit_ext {w : Lookahead} (a b : EntryExit w) (he : a.entry = b.entry)
    (hx : a.exit = b.exit) : a = b := by
  rcases a with ⟨a₁, a₂, _, _⟩
  rcases b with ⟨b₁, b₂, _, _⟩
  dsimp at he hx
  subst he
  subst hx
  rfl

/-- At equal thresholds the general predicate is the specialized `horizontalWCVTCPA0`. -/
theorem horizontalWCVTCPA0General_ofThresholds (p : HorizontalThresholds) (s v : Vec2) :
    horizontalWCVTCPA0General (.ofThresholds p) s v ↔ horizontalWCVTCPA0 p s v := Iff.rfl

/-- At equal thresholds the general raw endpoint algorithm is the equal-threshold one. -/
theorem horizontalTCPA0GeneralRawInterval_ofThresholds (p : HorizontalThresholds) (T : ℝ)
    (s v : Vec2) :
    horizontalTCPA0GeneralRawInterval (.ofThresholds p) T s v =
      horizontalTCPA0RawInterval p T s v := rfl

/-- Lean-original corollary (not a PVS port): at `DMOD = HMD = DTHR`, `TCPA = TTHR`, the general
predicate and interval coincide with the equal-threshold `horizontalWCVTCPA0` and
`horizontalTCPA0Interval`, and hence with `horizontalWCVTCPA`/`horizontalTCPAInterval`. -/
theorem horizontal_WCV_tcpa0_general_eq_specialized (p : HorizontalThresholds)
    (T : PositiveHorizon) (s v : Vec2) :
    (horizontalWCVTCPA0General (.ofThresholds p) s v ↔ horizontalWCVTCPA0 p s v) ∧
    (horizontalWCVTCPA0General (.ofThresholds p) s v ↔ horizontalWCVTCPA p s v) ∧
    horizontalTCPA0GeneralInterval (.ofThresholds p) T s v = horizontalTCPA0Interval p T s v ∧
    horizontalTCPA0GeneralInterval (.ofThresholds p) T s v = horizontalTCPAInterval p T s v := by
  have h₃ : horizontalTCPA0GeneralInterval (.ofThresholds p) T s v =
      horizontalTCPA0Interval p T s v :=
    entryExit_ext _ _ rfl rfl
  exact ⟨Iff.rfl, (horizontal_WCV_tcpa_eq p s v).symm, h₃,
    h₃.trans (horizontal_WCV_tcpa_interval_eq p T s v).symm⟩

end Daidalus

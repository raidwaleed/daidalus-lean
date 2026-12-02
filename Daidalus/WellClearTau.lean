module

public import Daidalus.WellClear
public import Daidalus.HorizontalTau

@[expose] public section

/-!
# Three-dimensional `safe_tau` well-clear instantiation and non-convexity

Independent translation of NASA DAIDALUS `PVS/WellClear/WCV_tau.pvs`.
Demonstrates why NASA distinguishes interval soundness (`WCV_interval_sound`) from
full interval correctness (`WCV_interval_correct`):
- `WCV_tau_not_locally_convex` proves that `WCV_tau` fails local convexity for
  *every* positive time threshold `TAU > 0` (strengthening NASA's hardcoded
  `DTHR = 1 nmi, TAU = 30` counterexample `WCV_tau_non_symmetric`).
- Consequently, no exact interval algorithm can exist for `WCV_tau` when `TAU > 0`.
- Nevertheless, `WCV_tau_interval_sound` holds via the weaker soundness-only
  composition theorem `WCV_interval_sound`, and `WCV_tau_detection_correct` still
  recovers exact existential 3D detection from soundness alone.
See `SOURCE_MAP.md` and `NOTICE.md`.
-/

namespace Daidalus

/-- Port of PVS `WCV_tau`. -/
def WCVTau (p : WellClearThresholds) (s v : Vec3) : Prop :=
  WCV p safeTauTimeVariable s v

/-- Port of PVS `WCV_tau_symmetric`. -/
theorem WCV_tau_symmetric (p : WellClearThresholds) :
    WCVSymmetric p safeTauTimeVariable :=
  WCV_symmetric p safeTauTimeVariable safe_tau_symm

/-- Universal non-convexity theorem: for *any* thresholds with `0 < p.horizontal.time`,
`WCV_tau` exhibits a warning / non-warning / warning gap along a constant-velocity
encounter with rational coordinates in `D` and `TAU`. -/
theorem WCV_tau_not_locally_convex (p : WellClearThresholds)
    (htau : 0 < p.horizontal.time) :
    ¬ WCVLocallyConvex p safeTauTimeVariable := by
  intro hconv
  set D := p.horizontal.distance
  set T₀ := p.horizontal.time
  have hD : 0 < D := p.horizontal.distance_pos
  set d := (24 / 25 : ℝ) * D
  set α := (1 / 3 : ℝ) * T₀
  set V := d / α
  have hd_pos : 0 < d := by positivity
  have hα_pos : 0 < α := by positivity
  have hV_pos : 0 < V := div_pos hd_pos hα_pos
  have hVα : V * α = d := div_mul_cancel₀ d (ne_of_gt hα_pos)
  let w : Lookahead := ⟨0, 3 * α, le_rfl, by linarith⟩
  let s : Vec3 := ((2 * d, d), 0)
  let v : Vec3 := ((-V, 0), 0)
  have hv_ok : verticalWCV p.vertical 0 0 := Or.inl (by
    simpa [abs_zero] using p.vertical.altitude_pos.le)
  have hv_ne : (-V, (0 : ℝ)) ≠ 0 := by
    intro h
    have hx : -V = 0 := congrArg Prod.fst h
    linarith
  have htca_eq : horizontalTCA (2 * d, d) (-V, 0) = 2 * α := by
    simp only [horizontalTCA, sqNorm, dot]
    field_simp [ne_of_gt hV_pos, ne_of_gt hα_pos]
    nlinarith [hVα]
  have hmiss_s : sqNorm ((2 * d, d) + horizontalTCA (2 * d, d) (-V, 0) • (-V, 0)) ≤ D ^ 2 := by
    rw [htca_eq]
    change (2 * d + 2 * α * (-V)) * (2 * d + 2 * α * (-V)) +
      (d + 2 * α * 0) * (d + 2 * α * 0) ≤ D ^ 2
    have hzero : 2 * d + 2 * α * (-V) = 0 := by nlinarith [hVα]
    rw [hzero]
    have hd_sq : d ^ 2 = (576 / 625 : ℝ) * D ^ 2 := by
      change ((24 / 25 : ℝ) * D) ^ 2 = (576 / 625 : ℝ) * D ^ 2
      ring
    nlinarith [sq_nonneg D]
  -- t₁ = α: converging with tau = 2*α = (2/3)*T₀ ≤ T₀ -> WCVTau holds
  have hw₁ : WCVTau p (s + α • v) v := by
    refine ⟨?_, by simpa [s, v] using hv_ok⟩
    change horizontalWCVTau p.horizontal ((2 * d, d) + α • (-V, 0)) (-V, 0)
    rw [horizontal_WCV_tau_rew]
    apply Or.inr
    have hs₁ : (2 * d, d) + α • (-V, 0) = (d, d) := by
      ext
      · change 2 * d + α * (-V) = d; nlinarith [hVα]
      · simp
    have hmiss₁ : sqNorm (((2 * d, d) + α • (-V, 0)) +
        horizontalTCA ((2 * d, d) + α • (-V, 0)) (-V, 0) • (-V, 0)) ≤ D ^ 2 := by
      rw [closest_point_advance (2 * d, d) (-V, 0) α hv_ne]
      exact hmiss_s
    refine ⟨?_, hmiss₁, ?_⟩
    · rw [hs₁]
      change d * (-V) + d * 0 < 0
      nlinarith
    · rw [hs₁]
      simp only [tau, sqNorm, dot]
      have hdot_neg : d * (-V) + d * 0 < 0 := by nlinarith
      rw [div_le_iff_of_neg hdot_neg]
      have hT₀ : T₀ = 3 * α := by change T₀ = 3 * ((1 / 3 : ℝ) * T₀); ring
      nlinarith [hVα]
  -- t₂ = (5/3)*α: outside DTHR (640/625 * D² > D²) AND tau = (10/9)*T₀ > T₀ -> ¬ WCVTau
  have hn₂ : ¬ WCVTau p (s + ((5 / 3 : ℝ) * α) • v) v := by
    intro hw
    have hh : horizontalWCVTau p.horizontal ((2 * d, d) + ((5 / 3 : ℝ) * α) • (-V, 0)) (-V, 0) :=
      hw.1
    rw [horizontal_WCV_tau_rew] at hh
    have hs₂ : (2 * d, d) + ((5 / 3 : ℝ) * α) • (-V, 0) = ((1 / 3 : ℝ) * d, d) := by
      ext
      · change 2 * d + (5 / 3 : ℝ) * α * (-V) = (1 / 3 : ℝ) * d; nlinarith [hVα]
      · simp
    rw [hs₂] at hh
    have hsq₂ : sqNorm ((1 / 3 : ℝ) * d, d) = (640 / 625 : ℝ) * D ^ 2 := by
      change ((1 / 3 : ℝ) * ((24 / 25 : ℝ) * D)) * ((1 / 3 : ℝ) * ((24 / 25 : ℝ) * D)) +
        ((24 / 25 : ℝ) * D) * ((24 / 25 : ℝ) * D) = (640 / 625 : ℝ) * D ^ 2
      ring
    rcases hh with hins | ⟨hdot, _, htau_le⟩
    · rw [hsq₂] at hins
      have hD2 : 0 < D ^ 2 := sq_pos_of_pos hD
      linarith
    · unfold tau at htau_le
      rw [div_le_iff_of_neg hdot] at htau_le
      have hsq_d : sqNorm ((1 / 3 : ℝ) * d, d) = (10 / 9 : ℝ) * d ^ 2 := by
        simp only [sqNorm, dot]; ring
      have hdot_d : dot ((1 / 3 : ℝ) * d, d) (-V, 0) = -(1 / 3 : ℝ) * d * V := by
        simp only [dot]; ring
      rw [hsq_d, hdot_d] at htau_le
      have hT₀ : T₀ = 3 * α := by change T₀ = 3 * ((1 / 3 : ℝ) * T₀); ring
      have hd2 : 0 < d ^ 2 := sq_pos_of_pos hd_pos
      nlinarith [hVα, hT₀]
  -- t₃ = 2*α: at closest approach (0, d), inside DTHR -> WCVTau holds
  have hw₃ : WCVTau p (s + (2 * α) • v) v := by
    refine ⟨?_, by simpa [s, v] using hv_ok⟩
    change horizontalWCVTau p.horizontal ((2 * d, d) + (2 * α) • (-V, 0)) (-V, 0)
    rw [horizontal_WCV_tau_rew]
    apply Or.inl
    rw [← htca_eq]
    exact hmiss_s
  exact hconv w s v ⟨α, (5 / 3 : ℝ) * α, 2 * α,
    ⟨hα_pos.le, by linarith⟩,
    ⟨by linarith, by linarith⟩,
    ⟨by linarith, by linarith⟩,
    by linarith, by linarith, hw₁, hn₂, hw₃⟩

/-- Port of PVS `WCV_tau.WCV_tau_non_symmetric` (`DTHR = 1 nmi = 1852 m, TAU = 30 s`
implies `¬ WCVLocallyConvex p safeTauTimeVariable`), derived directly from the
universal non-convexity theorem `WCV_tau_not_locally_convex`. -/
theorem WCV_tau_non_symmetric (p : WellClearThresholds)
    (_hd : p.horizontal.distance = 1852) (ht : p.horizontal.time = 30) :
    ¬ WCVLocallyConvex p safeTauTimeVariable :=
  WCV_tau_not_locally_convex p (by linarith)

/-- Port of PVS `WCV_tau_interval`. -/
noncomputable def WCVTauInterval (p : WellClearThresholds) (w : Lookahead)
    (s v : Vec3) : EntryExit w :=
  WCVInterval p safeTauTimeVariable (horizontalTauInterval p.horizontal) w s v

/-- Port of PVS `WCV_tau_interval_sound`, exercising the soundness-only 3D
composition theorem `WCV_interval_sound`. -/
theorem WCV_tau_interval_sound (p : WellClearThresholds) (w : Lookahead) (s v : Vec3) :
    IntervalSoundFor (fun t => WCVTau p (s + t • v) v) (WCVTauInterval p w s v) :=
  WCV_interval_sound p safeTauTimeVariable
    (horizontalTauInterval p.horizontal)
    (horizontal_WCV_tau_interval_sound p.horizontal) w s v

/-- Any sound interval gives an exact existential detection test, even when the
underlying well-clear volume is non-convex (as for `WCV_tau`). -/
theorem IntervalSoundFor.nonempty_iff {w : Lookahead} {pred : ℝ → Prop} {ee : EntryExit w}
    (hs : IntervalSoundFor pred ee) :
    ee.Nonempty ↔ ∃ t : ℝ, (w.start ≤ t ∧ t ≤ w.finish) ∧ pred t := by
  constructor
  · intro hn
    exact ⟨ee.entry, ee.entry_bounds, (hs.1 hn ee.entry ee.entry_bounds).2 (Or.inl rfl)⟩
  · exact hs.2

/-- Port of PVS `WCV_tau_detection`. -/
noncomputable def WCVTauDetection (p : WellClearThresholds) (B : ℝ) (hB : 0 ≤ B)
    (T : PositiveHorizon) (s v : Vec3) : Prop :=
  WCVDetection p safeTauTimeVariable (horizontalTauInterval p.horizontal) B hB T s v

/-- Port of PVS `WCV_tau_detection_correct` on the source domain `0 ≤ B < T`,
proved from soundness alone without assuming horizontal interval correctness. -/
theorem WCV_tau_detection_correct (p : WellClearThresholds) (w : Lookahead)
    (s v : Vec3) :
    WCVTauDetection p w.start w.start_nonneg w.horizon s v ↔
      ∃ t : ℝ, (w.start ≤ t ∧ t ≤ w.finish) ∧ WCVTau p (s + t • v) v := by
  classical
  have he : ¬ w.start = w.horizon.val := ne_of_lt w.valid
  have hr : ¬ w.horizon.val < w.start := not_lt.mpr w.valid.le
  unfold WCVTauDetection WCVDetection
  rw [dite_eq_right he, dite_eq_right hr]
  exact (WCV_tau_interval_sound p w s v).nonempty_iff

/-- All-window extension of `WCV_tau_detection_correct` (including `B = T` and `T < B`). -/
theorem WCV_tau_detection_all_windows_correct (p : WellClearThresholds) (B : ℝ) (hB : 0 ≤ B)
    (T : PositiveHorizon) (s v : Vec3) :
    WCVTauDetection p B hB T s v ↔
      ∃ t : ℝ, (B ≤ t ∧ t ≤ T.val) ∧ WCVTau p (s + t • v) v := by
  classical
  by_cases he : B = T.val
  · unfold WCVTauDetection WCVDetection
    rw [dite_eq_left he]
    constructor
    · intro hw; exact ⟨B, ⟨le_rfl, he.le⟩, hw⟩
    · rintro ⟨t, ht, hw⟩
      have htB : t = B := by linarith [ht.1, ht.2]
      exact htB ▸ hw
  · by_cases hr : T.val < B
    · unfold WCVTauDetection WCVDetection
      rw [dite_eq_right he, dite_eq_left hr]
      constructor
      · exact False.elim
      · rintro ⟨t, ht, _⟩; linarith [ht.1, ht.2]
    · let w : Lookahead := ⟨B, T.val, hB, lt_of_le_of_ne (le_of_not_gt hr) he⟩
      exact WCV_tau_detection_correct p w s v

end Daidalus

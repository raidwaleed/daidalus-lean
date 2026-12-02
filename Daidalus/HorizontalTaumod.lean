module

public import Daidalus.HorizontalInterval

@[expose] public section

/-!
# Horizontal modified-tau (`taumod`) well-clear detector

Independent real-valued translation of NASA DAIDALUS `PVS/WellClear/horizontal_WCV_taumod.pvs`
together with its supporting definitions and lemmas from `PVS/TCASII/tcas_tau.pvs`,
`PVS/TCASII/horizontal_RA.pvs`, `PVS/TCASII/tcasra2d.pvs`, and `reals/quadratic.pvs`.
See `SOURCE_MAP.md` and `NOTICE.md`.
-/

namespace Daidalus

/-- PVS `reals/quadratic.discr`. -/
def discr (a b c : ℝ) : ℝ := b ^ 2 - 4 * a * c

/-- PVS `reals/quadratic.root`. Source uses it only for `a ≠ 0` and `0 ≤ discr a b c`. -/
noncomputable def quadRoot (a b c eps : ℝ) : ℝ :=
  (-b + eps * Real.sqrt (discr a b c)) / (2 * a)

/-- PVS `vectors/vectors_2D.norm`. -/
noncomputable def norm2 (s : Vec2) : ℝ := Real.sqrt (sqNorm s)

theorem norm2_nonneg (s : Vec2) : 0 ≤ norm2 s := Real.sqrt_nonneg (sqNorm s)

theorem norm2_sq (s : Vec2) : (norm2 s) ^ 2 = sqNorm s :=
  Real.sq_sqrt (sqNorm_nonneg s)

theorem norm2_le_iff {s : Vec2} {d : ℝ} (hd : 0 ≤ d) :
    norm2 s ≤ d ↔ sqNorm s ≤ d ^ 2 := by
  unfold norm2
  exact Real.sqrt_le_iff.trans (and_iff_right hd)

theorem norm2_pos {s : Vec2} (hs : s ≠ 0) : 0 < norm2 s :=
  Real.sqrt_pos.mpr (sqNorm_pos hs)

theorem position_ne_zero_of_dot_ne_zero {s v : Vec2} (h : dot s v ≠ 0) : s ≠ 0 := by
  rintro rfl
  apply h
  simp [dot]

theorem quad_le_zero_iff {a b c x : ℝ} (ha : 0 < a) :
    a * x ^ 2 + b * x + c ≤ 0 ↔
      0 ≤ discr a b c ∧ quadRoot a b c (-1) ≤ x ∧ x ≤ quadRoot a b c 1 := by
  have he : 4 * a * (a * x ^ 2 + b * x + c) = (2 * a * x + b) ^ 2 - discr a b c := by
    unfold discr
    ring
  have hq : a * x ^ 2 + b * x + c ≤ 0 ↔ (2 * a * x + b) ^ 2 ≤ discr a b c := by
    constructor <;> intro h <;> nlinarith
  have hsq : (2 * a * x + b) ^ 2 ≤ discr a b c ↔
      0 ≤ discr a b c ∧
        -Real.sqrt (discr a b c) ≤ 2 * a * x + b ∧
        2 * a * x + b ≤ Real.sqrt (discr a b c) := by
    constructor
    · intro h
      have hd : 0 ≤ discr a b c := le_trans (sq_nonneg _) h
      have hr := Real.sqrt_nonneg (discr a b c)
      have hr2 := Real.sq_sqrt hd
      exact ⟨hd, by nlinarith, by nlinarith⟩
    · rintro ⟨hd, hlo, hhi⟩
      have hr2 := Real.sq_sqrt hd
      have hp := mul_nonneg
        (by linarith : 0 ≤ (2 * a * x + b) + Real.sqrt (discr a b c))
        (by linarith : 0 ≤ Real.sqrt (discr a b c) - (2 * a * x + b))
      nlinarith
  rw [hq, hsq]
  have ha2 : 0 < 2 * a := by linarith
  simp only [quadRoot, neg_one_mul, one_mul, div_le_iff₀ ha2, le_div_iff₀ ha2]
  constructor <;> rintro ⟨hd, hlo, hhi⟩ <;> exact ⟨hd, by nlinarith, by nlinarith⟩

theorem quadRoot_proximity_eq_thetaD (p : HorizontalThresholds) (s v : Vec2) (eps : ℝ) :
    quadRoot (sqNorm v) (2 * dot s v) (sqNorm s - p.distance ^ 2) eps = thetaD p s v eps := by
  have hdiscr : discr (sqNorm v) (2 * dot s v) (sqNorm s - p.distance ^ 2) =
      4 * horizontalDelta p s v := by
    unfold discr
    rw [horizontalDelta_equiv]
    ring
  have hsqrt : Real.sqrt (discr (sqNorm v) (2 * dot s v) (sqNorm s - p.distance ^ 2)) =
      2 * Real.sqrt (horizontalDelta p s v) := by
    rw [hdiscr, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
    have h4 : Real.sqrt (4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num]
      exact Real.sqrt_sq (by norm_num)
    rw [h4]
  unfold quadRoot thetaD
  rw [hsqrt]
  ring

/-- PVS `TCASII/tcas_tau.tau_mod`, valid when `dot s v ≠ 0`. -/
noncomputable def tauMod (p : HorizontalThresholds) (s v : Vec2) : ℝ :=
  let r := norm2 s
  let c := -(dot s v) / r
  (r - p.distance ^ 2 / r) / c

/-- PVS `TCASII/tcas_tau.tau_mod_def`. -/
noncomputable def tauModDef (p : HorizontalThresholds) (s v : Vec2) : ℝ :=
  (p.distance ^ 2 - sqNorm s) / dot s v

/-- Port of PVS `TCASII/tcas_tau.tau_mod_eq`. -/
theorem tau_mod_eq (p : HorizontalThresholds) (s v : Vec2) (h : dot s v ≠ 0) :
    tauMod p s v = tauModDef p s v := by
  have hrpos : 0 < norm2 s := norm2_pos (position_ne_zero_of_dot_ne_zero h)
  have hrne : norm2 s ≠ 0 := ne_of_gt hrpos
  have hrsq : (norm2 s) ^ 2 = sqNorm s := norm2_sq s
  unfold tauMod tauModDef
  field_simp [hrne, h]
  nlinarith [hrsq]

/-- PVS `TCASII/tcas_tau.tau_current`. -/
noncomputable def tauCurrent (p : HorizontalThresholds) (so vo si vi : Vec2) : ℝ :=
  tauModDef p (so - si) (vo - vi)

/-- Port of PVS `TCASII/tcas_tau.tau_mod_current`. -/
theorem tau_mod_current (p : HorizontalThresholds) (so vo si vi : Vec2)
    (h : dot (so - si) (vo - vi) ≠ 0) :
    tauMod p (so - si) (vo - vi) = tauCurrent p so vo si vi :=
  tau_mod_eq p (so - si) (vo - vi) h

/-- Port of PVS `TCASII/tcas_tau.tau_mod_tca`. -/
theorem tau_mod_tca (p : HorizontalThresholds) (s v : Vec2)
    (hd : 0 ≤ horizontalDelta p s v) (hc : dot s v < 0) :
    tauMod p s v ≤ horizontalTCA s v := by
  rw [tau_mod_eq p s v (ne_of_lt hc)]
  have hv := sqNorm_pos (velocity_ne_zero_of_dot_ne_zero (ne_of_lt hc))
  unfold tauModDef horizontalTCA
  rw [div_le_iff_of_neg hc, div_mul_eq_mul_div, div_le_iff₀ hv]
  rw [horizontalDelta_equiv] at hd
  nlinarith

/-- Port of PVS `TCASII/tcas_tau.tau_mod_Theta_D`. -/
theorem tau_mod_Theta_D (p : HorizontalThresholds) (s v : Vec2)
    (hd : 0 ≤ horizontalDelta p s v) (hc : dot s v < 0) (hs : p.distance ^ 2 ≤ sqNorm s)
    (hv : v ≠ 0) :
    thetaD p s v (-1) ≤ tauMod p s v := by
  rw [tau_mod_eq p s v (ne_of_lt hc)]
  have ha := sqNorm_pos hv
  have hsqrt_nonneg := Real.sqrt_nonneg (horizontalDelta p s v)
  have hsqrt_sq := Real.sq_sqrt hd
  have hd_le : horizontalDelta p s v ≤ (dot s v) ^ 2 := by
    rw [horizontalDelta_equiv]
    nlinarith [ha.le]
  have hsqrt_le : Real.sqrt (horizontalDelta p s v) ≤ -dot s v := by
    nlinarith
  unfold thetaD tauModDef
  rw [le_div_iff_of_neg hc, div_mul_eq_mul_div, le_div_iff₀ ha]
  have hdeq := horizontalDelta_equiv p s v
  have hprod :
      0 ≤ Real.sqrt (horizontalDelta p s v) * (-dot s v - Real.sqrt (horizontalDelta p s v)) :=
    mul_nonneg hsqrt_nonneg (by linarith)
  nlinarith

/-- PVS `horizontal_WCV_taumod.taumod`. -/
noncomputable def taumod (p : HorizontalThresholds) (s v : Vec2) : ℝ :=
  if dot s v < 0 then tauModDef p s v else -1

/-- Port of the PVS `taumod_timevar` subtype judgement. -/
theorem taumod_timevar (p : HorizontalThresholds) (s v : Vec2) (h : 0 < dot s v) :
    taumod p s v < 0 := by
  have hn : ¬ dot s v < 0 := not_lt.mpr h.le
  simp [taumod, hn]

noncomputable def taumodTimeVariable (p : HorizontalThresholds) : TimeVariable :=
  ⟨taumod p, taumod_timevar p⟩

/-- Port of the PVS `taumod_pre_timevar` subtype judgement. -/
theorem taumod_pre_timevar (p : HorizontalThresholds) :
    preTimeVariable p (taumodTimeVariable p) := by
  intro s v hp
  change 0 < taumod p s v
  simp only [taumod, hp.1, ↓reduceIte, tauModDef]
  exact div_pos_of_neg_of_neg (by linarith [hp.2.1]) hp.1

/-- Port of PVS `taumod_symm`. -/
theorem taumod_symm (p : HorizontalThresholds) : (taumodTimeVariable p).Symmetric := by
  intro s v
  change taumod p s v = taumod p (-s) (-v)
  simp [taumod, tauModDef]

/-- Port of PVS `horizontal_WCV_taumod`. -/
def horizontalWCVTaumod (p : HorizontalThresholds) (s v : Vec2) : Prop :=
  horizontalWCV p (taumodTimeVariable p) s v

/-- Port of PVS `horizontal_WCV_taumod_symm`. -/
theorem horizontal_WCV_taumod_symm (p : HorizontalThresholds) (s v : Vec2) :
    horizontalWCVTaumod p s v ↔ horizontalWCVTaumod p (-s) (-v) :=
  horizontal_WCV_symm p (taumodTimeVariable p) (taumod_symm p) s v

/-- Port of PVS `horizontal_WCV_taumod_rew`. -/
theorem horizontal_WCV_taumod_rew (p : HorizontalThresholds) (s v : Vec2) :
    horizontalWCVTaumod p s v ↔
      (sqNorm s ≤ p.distance ^ 2 ∨
        (dot s v < 0 ∧ sqNorm (s + horizontalTCA s v • v) ≤ p.distance ^ 2 ∧
          tauMod p s v ≤ p.time)) := by
  constructor
  · intro hw
    by_cases hins : sqNorm s ≤ p.distance ^ 2
    · exact Or.inl hins
    · have hc := horizontalWCV_converging p (taumodTimeVariable p) s v hins hw
      rcases hw with h | ⟨hmiss, _, htime⟩
      · exact False.elim (hins h)
      · have htaumod : taumodTimeVariable p s v = tauMod p s v := by
          change taumod p s v = tauMod p s v
          simp only [taumod, hc, ↓reduceIte]
          exact (tau_mod_eq p s v (ne_of_lt hc)).symm
        exact Or.inr ⟨hc, by simpa only [tcpa_eq_horizontalTCA] using hmiss,
          htaumod ▸ htime⟩
  · rintro (h | ⟨hc, hmiss, htime⟩)
    · exact Or.inl h
    · by_cases hins : sqNorm s ≤ p.distance ^ 2
      · exact Or.inl hins
      · have hp : preLe p s v := ⟨hc, lt_of_not_ge hins,
          by simpa only [tcpa_eq_horizontalTCA] using hmiss⟩
        have hpos : 0 < taumodTimeVariable p s v := taumod_pre_timevar p s v hp
        have htaumod : taumodTimeVariable p s v = tauMod p s v := by
          change taumod p s v = tauMod p s v
          simp only [taumod, hc, ↓reduceIte]
          exact (tau_mod_eq p s v (ne_of_lt hc)).symm
        exact Or.inr ⟨by simpa only [tcpa_eq_horizontalTCA] using hmiss,
          hpos.le, htaumod.symm ▸ htime⟩

/-- PVS `TCASII/horizontal_RA.horizontal_RA`. -/
def horizontalRA (p : HorizontalThresholds) (so vo si vi : Vec2) : Prop :=
  let s := so - si
  let v := vo - vi
  if 0 ≤ dot s v then norm2 s ≤ p.distance
  else norm2 s ≤ p.distance ∨ tauCurrent p so vo si vi ≤ p.time

/-- PVS `TCASII/horizontal_RA.horizontal_RA_at`. -/
def horizontalRAAt (p : HorizontalThresholds) (so vo si vi : Vec2) (t : ℝ) : Prop :=
  horizontalRA p (so + t • vo) vo (si + t • vi) vi

theorem relative_advance (so vo si vi : Vec2) (t : ℝ) :
    (so + t • vo) - (si + t • vi) = (so - si) + t • (vo - vi) := by
  ext <;> simp [smul_eq_mul] <;> ring

/-- Port of PVS `TCASII/horizontal_RA.horizontal_RA_at_rewrite`. -/
theorem horizontal_RA_at_rewrite (p : HorizontalThresholds) (so vo si vi : Vec2)
    (t : ℝ) (ht : 0 ≤ t) :
    let s := so - si
    let v := vo - vi
    horizontalRAAt p so vo si vi t ↔
      (sqNorm (s + t • v) ≤ p.distance ^ 2 ∨
        (p.distance ^ 2 < sqNorm (s + t • v) ∧ dot s v < 0 ∧ dot (s + t • v) v ≤ 0 ∧
          sqNorm (s + t • v) + p.time * dot (s + t • v) v - p.distance ^ 2 ≤ 0)) := by
  intro s v
  have hrel : (so + t • vo) - (si + t • vi) = s + t • v := relative_advance so vo si vi t
  have hnorm : norm2 (s + t • v) ≤ p.distance ↔ sqNorm (s + t • v) ≤ p.distance ^ 2 :=
    norm2_le_iff p.distance_pos.le
  unfold horizontalRAAt horizontalRA
  dsimp only
  rw [hrel]
  by_cases hdt : 0 ≤ dot (s + t • v) v
  · rw [ite_eq_left hdt, hnorm]
    constructor
    · intro h; exact Or.inl h
    · rintro (h | ⟨hout, _, hle, hq⟩)
      · exact h
      · have hzero : dot (s + t • v) v = 0 := le_antisymm hle hdt
        rw [hzero, mul_zero, add_zero] at hq
        linarith
  · rw [ite_eq_right hdt, hnorm]
    have hlt : dot (s + t • v) v < 0 := lt_of_not_ge hdt
    have hsdot : dot s v < 0 := by
      rw [dot_advance] at hlt
      have htv : 0 ≤ t * sqNorm v := mul_nonneg ht (sqNorm_nonneg v)
      linarith
    have htau : tauCurrent p (so + t • vo) vo (si + t • vi) vi ≤ p.time ↔
        sqNorm (s + t • v) + p.time * dot (s + t • v) v - p.distance ^ 2 ≤ 0 := by
      unfold tauCurrent tauModDef
      rw [hrel, div_le_iff_of_neg hlt]
      constructor <;> intro h <;> linarith
    rw [htau]
    by_cases hins : sqNorm (s + t • v) ≤ p.distance ^ 2
    · simp [hins]
    · have hout : p.distance ^ 2 < sqNorm (s + t • v) := lt_of_not_ge hins
      simp [hins, hout, hsdot, hlt.le]

/-- Port of PVS `horizontal_WCV_taumod_RA`. -/
theorem horizontal_WCV_taumod_RA (p : HorizontalThresholds) (so vo si vi : Vec2) :
    let s := so - si
    let v := vo - vi
    horizontalWCVTaumod p s v ↔
      (horizontalRA p so vo si vi ∧ ∃ t : ℝ, 0 ≤ t ∧ sqNorm (s + t • v) ≤ p.distance ^ 2) := by
  intro s v
  rw [horizontal_WCV_taumod_rew]
  have hnorm : norm2 s ≤ p.distance ↔ sqNorm s ≤ p.distance ^ 2 :=
    norm2_le_iff p.distance_pos.le
  constructor
  · rintro (hins | ⟨hc, hmiss, htau⟩)
    · refine ⟨?_, 0, le_rfl, by simpa using hins⟩
      unfold horizontalRA
      dsimp only
      split_ifs
      · exact hnorm.mpr hins
      · exact Or.inl (hnorm.mpr hins)
    · have htca_pos : 0 < horizontalTCA s v := by
        rw [← tcpa_eq_horizontalTCA]
        exact tcpa_pos_of_converging hc
      refine ⟨?_, horizontalTCA s v, htca_pos.le, hmiss⟩
      unfold horizontalRA
      dsimp only
      rw [ite_eq_right (not_le.mpr hc)]
      rw [tau_mod_current p so vo si vi (ne_of_lt hc)] at htau
      exact Or.inr htau
  · rintro ⟨hra, t, ht, hprox⟩
    by_cases hins : sqNorm s ≤ p.distance ^ 2
    · exact Or.inl hins
    · have hc : dot s v < 0 := by
        by_contra hge
        have hdot : 0 ≤ dot s v := le_of_not_gt hge
        rw [sqNorm_advance] at hprox
        have h1 : 0 ≤ 2 * t * dot s v := mul_nonneg (by linarith) hdot
        have h2 : 0 ≤ t ^ 2 * sqNorm v := mul_nonneg (sq_nonneg t) (sqNorm_nonneg v)
        linarith
      have hv : v ≠ 0 := velocity_ne_zero_of_dot_ne_zero (ne_of_lt hc)
      have hd : 0 ≤ horizontalDelta p s v :=
        ((horizontal_proximity_iff p s v t hv).mp hprox).1
      have hmiss : sqNorm (s + horizontalTCA s v • v) ≤ p.distance ^ 2 :=
        (horizontalDelta_nonneg_iff p s v hv).mp hd
      unfold horizontalRA at hra
      dsimp only at hra
      rw [ite_eq_right (not_le.mpr hc), hnorm] at hra
      rcases hra with h | htau
      · exact Or.inl h
      · rw [← tau_mod_current p so vo si vi (ne_of_lt hc)] at htau
        exact Or.inr ⟨hc, hmiss, htau⟩

/-- The quadratic coefficients `(a, b, c)` governing `taumod(s + t•v, v) ≤ TTHR`. -/
def taumodA (v : Vec2) : ℝ := sqNorm v

def taumodB (p : HorizontalThresholds) (s v : Vec2) : ℝ :=
  2 * dot s v + p.time * sqNorm v

def taumodC (p : HorizontalThresholds) (s v : Vec2) : ℝ :=
  sqNorm s + p.time * dot s v - p.distance ^ 2

theorem taumod_quad_eval (p : HorizontalThresholds) (s v : Vec2) (t : ℝ) :
    taumodA v * t ^ 2 + taumodB p s v * t + taumodC p s v =
      sqNorm (s + t • v) + p.time * dot (s + t • v) v - p.distance ^ 2 := by
  unfold taumodA taumodB taumodC
  rw [sqNorm_advance, dot_advance]
  ring

theorem taumod_discr_eq (p : HorizontalThresholds) (s v : Vec2) :
    discr (taumodA v) (taumodB p s v) (taumodC p s v) =
      4 * horizontalDelta p s v + p.time ^ 2 * (sqNorm v) ^ 2 := by
  unfold discr taumodA taumodB taumodC
  rw [horizontalDelta_equiv]
  ring

theorem taumod_discr_nonneg_of_delta (p : HorizontalThresholds) (s v : Vec2)
    (hd : 0 ≤ horizontalDelta p s v) :
    0 ≤ discr (taumodA v) (taumodB p s v) (taumodC p s v) := by
  rw [taumod_discr_eq]
  nlinarith [sq_nonneg (p.time * sqNorm v)]

theorem taumod_roots_order (p : HorizontalThresholds) (s v : Vec2) (hv : v ≠ 0)
    (hd : 0 ≤ horizontalDelta p s v) :
    quadRoot (taumodA v) (taumodB p s v) (taumodC p s v) (-1) ≤ thetaD p s v (-1) ∧
    horizontalTCA s v ≤ quadRoot (taumodA v) (taumodB p s v) (taumodC p s v) 1 ∧
    quadRoot (taumodA v) (taumodB p s v) (taumodC p s v) 1 ≤ thetaD p s v 1 := by
  have ha := sqNorm_pos hv
  have ha2 : 0 < 2 * sqNorm v := by linarith
  have htau_v : 0 ≤ p.time * sqNorm v := mul_nonneg p.time_nonneg ha.le
  set d := discr (taumodA v) (taumodB p s v) (taumodC p s v)
  have hdiscr_eq : d = 4 * horizontalDelta p s v + p.time ^ 2 * (sqNorm v) ^ 2 :=
    taumod_discr_eq p s v
  have hdiscr_nn : 0 ≤ d := taumod_discr_nonneg_of_delta p s v hd
  have hsqD := Real.sq_sqrt hd
  have hsqR := Real.sq_sqrt hdiscr_nn
  have hrD := Real.sqrt_nonneg (horizontalDelta p s v)
  have hrR := Real.sqrt_nonneg d
  have hge_2sqrtD : 2 * Real.sqrt (horizontalDelta p s v) ≤ Real.sqrt d := by
    nlinarith [sq_nonneg (p.time * sqNorm v)]
  have hge_tv : p.time * sqNorm v ≤ Real.sqrt d := by
    nlinarith
  have hle_sum : Real.sqrt d ≤ 2 * Real.sqrt (horizontalDelta p s v) + p.time * sqNorm v := by
    have hprod : 0 ≤ 4 * p.time * sqNorm v * Real.sqrt (horizontalDelta p s v) :=
      mul_nonneg (by nlinarith) hrD
    nlinarith
  have hqneg : quadRoot (taumodA v) (taumodB p s v) (taumodC p s v) (-1) =
      (-(2 * dot s v + p.time * sqNorm v) - Real.sqrt d) / (2 * sqNorm v) := by
    change (-(2 * dot s v + p.time * sqNorm v) + (-1) * Real.sqrt d) / (2 * sqNorm v) = _
    ring
  have hqpos : quadRoot (taumodA v) (taumodB p s v) (taumodC p s v) 1 =
      (-(2 * dot s v + p.time * sqNorm v) + Real.sqrt d) / (2 * sqNorm v) := by
    change (-(2 * dot s v + p.time * sqNorm v) + 1 * Real.sqrt d) / (2 * sqNorm v) = _
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [hqneg]
    unfold thetaD
    rw [div_le_iff₀ ha2, div_mul_eq_mul_div, le_div_iff₀ ha]
    nlinarith
  · rw [hqpos]
    unfold horizontalTCA
    rw [le_div_iff₀ ha2, div_mul_eq_mul_div, div_le_iff₀ ha]
    nlinarith
  · rw [hqpos]
    unfold thetaD
    rw [div_le_iff₀ ha2, div_mul_eq_mul_div, le_div_iff₀ ha]
    nlinarith

/-- Port of PVS `TCASII/tcasra2d.RA2D_entry_le_Theta`. -/
theorem RA2D_entry_le_Theta (p : HorizontalThresholds) (so vo si vi : Vec2)
    (ha : 0 < taumodA (vo - vi))
    (_hdot : dot (so - si) (vo - vi) < 0)
    (_hdiscr : 0 ≤ discr (taumodA (vo - vi)) (taumodB p (so - si) (vo - vi))
      (taumodC p (so - si) (vo - vi)))
    (hd : 0 ≤ horizontalDelta p (so - si) (vo - vi))
    (_hs : p.distance ^ 2 < sqNorm (so - si)) :
    quadRoot (taumodA (vo - vi)) (taumodB p (so - si) (vo - vi))
      (taumodC p (so - si) (vo - vi)) (-1) ≤
      thetaD p (so - si) (vo - vi) (-1) := by
  have hv : vo - vi ≠ 0 := by
    intro h
    rw [taumodA, h, sqNorm_zero] at ha
    exact lt_irrefl 0 ha
  exact (taumod_roots_order p (so - si) (vo - vi) hv hd).1

/-- PVS `TCASII/tcasra2d.RA2D_interval`, parameterized by `B ≤ T`. -/
noncomputable def RA2DInterval (p : HorizontalThresholds) (B T : ℝ)
    (so vo si vi : Vec2) : ℝ × ℝ :=
  let s := so - si
  let v := vo - vi
  let aa := taumodA v
  let bb := taumodB p s v
  let cc := taumodC p s v
  if aa = 0 ∧ sqNorm s ≤ p.distance ^ 2 then (B, T)
  else if sqNorm s ≤ p.distance ^ 2 then
    (B, quadRoot (sqNorm v) (2 * dot s v) (sqNorm s - p.distance ^ 2) 1)
  else if 0 ≤ dot s v ∨ discr aa bb cc < 0 then (T + 1, 0)
  else if 0 ≤ horizontalDelta p s v then (quadRoot aa bb cc (-1), thetaD p s v 1)
  else (quadRoot aa bb cc (-1), quadRoot aa bb cc 1)

theorem taumod_root_lt_tca_of_delta_neg (p : HorizontalThresholds) (s v : Vec2)
    (hv : v ≠ 0) (hd : horizontalDelta p s v < 0)
    (hdiscr : 0 ≤ discr (taumodA v) (taumodB p s v) (taumodC p s v)) :
    quadRoot (taumodA v) (taumodB p s v) (taumodC p s v) 1 < horizontalTCA s v := by
  have ha := sqNorm_pos hv
  have ha2 : 0 < 2 * sqNorm v := by linarith
  have htau_v : 0 ≤ p.time * sqNorm v := mul_nonneg p.time_nonneg ha.le
  set d := discr (taumodA v) (taumodB p s v) (taumodC p s v)
  have hdiscr_eq : d = 4 * horizontalDelta p s v + p.time ^ 2 * (sqNorm v) ^ 2 :=
    taumod_discr_eq p s v
  have hsqR := Real.sq_sqrt hdiscr
  have hrR := Real.sqrt_nonneg d
  have hlt_tv : Real.sqrt d < p.time * sqNorm v := by
    nlinarith
  have hqpos : quadRoot (taumodA v) (taumodB p s v) (taumodC p s v) 1 =
      (-(2 * dot s v + p.time * sqNorm v) + Real.sqrt d) / (2 * sqNorm v) := by
    change (-(2 * dot s v + p.time * sqNorm v) + 1 * Real.sqrt d) / (2 * sqNorm v) = _
    ring
  rw [hqpos]
  unfold horizontalTCA
  rw [div_lt_iff₀ ha2, div_mul_eq_mul_div, lt_div_iff₀ ha]
  nlinarith

/-- Port of PVS `TCASII/tcasra2d.RA2D_interval_def`. -/
theorem RA2D_interval_def (p : HorizontalThresholds) (B T : ℝ) (hB : 0 ≤ B) (_hBT : B ≤ T)
    (so vo si vi : Vec2) (t : ℝ) (ht : B ≤ t ∧ t ≤ T) :
    horizontalRAAt p so vo si vi t ↔
      (RA2DInterval p B T so vo si vi).1 ≤ t ∧
      t ≤ (RA2DInterval p B T so vo si vi).2 := by
  classical
  have ht0 : 0 ≤ t := le_trans hB ht.1
  set s := so - si
  set v := vo - vi
  have hrew := horizontal_RA_at_rewrite p so vo si vi t ht0
  change horizontalRAAt p so vo si vi t ↔
    (sqNorm (s + t • v) ≤ p.distance ^ 2 ∨
      (p.distance ^ 2 < sqNorm (s + t • v) ∧ dot s v < 0 ∧ dot (s + t • v) v ≤ 0 ∧
        sqNorm (s + t • v) + p.time * dot (s + t • v) v - p.distance ^ 2 ≤ 0)) at hrew
  rw [hrew]
  unfold RA2DInterval
  dsimp only
  change _ ↔
    (if taumodA v = 0 ∧ sqNorm s ≤ p.distance ^ 2 then (B, T)
      else if sqNorm s ≤ p.distance ^ 2 then
        (B, quadRoot (sqNorm v) (2 * dot s v) (sqNorm s - p.distance ^ 2) 1)
      else if 0 ≤ dot s v ∨ discr (taumodA v) (taumodB p s v) (taumodC p s v) < 0 then (T + 1, 0)
      else if 0 ≤ horizontalDelta p s v then
        (quadRoot (taumodA v) (taumodB p s v) (taumodC p s v) (-1), thetaD p s v 1)
      else
        (quadRoot (taumodA v) (taumodB p s v) (taumodC p s v) (-1),
         quadRoot (taumodA v) (taumodB p s v) (taumodC p s v) 1)).1 ≤ t ∧
    t ≤
    (if taumodA v = 0 ∧ sqNorm s ≤ p.distance ^ 2 then (B, T)
      else if sqNorm s ≤ p.distance ^ 2 then
        (B, quadRoot (sqNorm v) (2 * dot s v) (sqNorm s - p.distance ^ 2) 1)
      else if 0 ≤ dot s v ∨ discr (taumodA v) (taumodB p s v) (taumodC p s v) < 0 then (T + 1, 0)
      else if 0 ≤ horizontalDelta p s v then
        (quadRoot (taumodA v) (taumodB p s v) (taumodC p s v) (-1), thetaD p s v 1)
      else
        (quadRoot (taumodA v) (taumodB p s v) (taumodC p s v) (-1),
         quadRoot (taumodA v) (taumodB p s v) (taumodC p s v) 1)).2
  by_cases hv : v = 0
  · have ha0 : taumodA v = 0 := by simp [taumodA, hv]
    by_cases hs : sqNorm s ≤ p.distance ^ 2
    · have h1 : taumodA v = 0 ∧ sqNorm s ≤ p.distance ^ 2 := ⟨ha0, hs⟩
      rw [ite_eq_left h1]
      simp [hv, hs, ht.1, ht.2]
    · have h1 : ¬ (taumodA v = 0 ∧ sqNorm s ≤ p.distance ^ 2) := fun h => hs h.2
      have hdot0 : dot s v = 0 := by simp [hv]
      have hbad : 0 ≤ dot s v ∨ discr (taumodA v) (taumodB p s v) (taumodC p s v) < 0 :=
        Or.inl (by linarith)
      rw [ite_eq_right h1, ite_eq_right hs, ite_eq_left hbad]
      constructor
      · rintro (h | ⟨_, hlt, _, _⟩)
        · simp [hv] at h; exact False.elim (hs h)
        · linarith
      · rintro ⟨h1, _⟩; linarith [ht.2]
  · have ha_pos : 0 < taumodA v := sqNorm_pos hv
    have ha_ne : taumodA v ≠ 0 := ne_of_gt ha_pos
    have h1 : ¬ (taumodA v = 0 ∧ sqNorm s ≤ p.distance ^ 2) := fun h => ha_ne h.1
    rw [ite_eq_right h1]
    by_cases hs : sqNorm s ≤ p.distance ^ 2
    · rw [ite_eq_left hs, quadRoot_proximity_eq_thetaD]
      have hzero := (horizontal_proximity_iff p s v 0 hv).mp (by simpa using hs)
      have hprox := horizontal_proximity_iff p s v t hv
      have hk := thetaD_brackets_tca p s v hv
      rw [hprox]
      constructor
      · rintro (⟨_, _, hhi⟩ | ⟨_, _, hdt, _⟩)
        · exact ⟨ht.1, hhi⟩
        · have htle : t ≤ horizontalTCA s v := by
            rw [dot_advance] at hdt
            have hmul := horizontalTCA_mul s v hv
            nlinarith [sqNorm_pos hv]
          exact ⟨ht.1, le_trans htle hk.2⟩
      · rintro ⟨_, hhi⟩
        exact Or.inl ⟨hzero.1, le_trans hzero.2.1 ht0, hhi⟩
    · rw [ite_eq_right hs]
      by_cases hbad : 0 ≤ dot s v ∨ discr (taumodA v) (taumodB p s v) (taumodC p s v) < 0
      · rw [ite_eq_left hbad]
        apply iff_of_false _ (by rintro ⟨h1, _⟩; linarith [ht.2])
        rcases hbad with hdot | hdn
        · rintro (h | ⟨_, hlt, _, _⟩)
          · rw [sqNorm_advance] at h
            have h1 : 0 ≤ 2 * t * dot s v := mul_nonneg (by linarith) hdot
            have h2 : 0 ≤ t ^ 2 * sqNorm v := mul_nonneg (sq_nonneg t) (sqNorm_nonneg v)
            linarith
          · linarith
        · rintro (h | ⟨_, _, _, hq⟩)
          · have hd := ((horizontal_proximity_iff p s v t hv).mp h).1
            have := taumod_discr_nonneg_of_delta p s v hd
            linarith
          · rw [← taumod_quad_eval p s v t] at hq
            have := ((quad_le_zero_iff ha_pos).mp hq).1
            linarith
      · rw [ite_eq_right hbad]
        have hbad' := not_or.mp hbad
        have hdot : dot s v < 0 := lt_of_not_ge hbad'.1
        have hdiscr : 0 ≤ discr (taumodA v) (taumodB p s v) (taumodC p s v) :=
          le_of_not_gt hbad'.2
        by_cases hd : 0 ≤ horizontalDelta p s v
        · rw [ite_eq_left hd]
          have hord := taumod_roots_order p s v hv hd
          have hk := thetaD_brackets_tca p s v hv
          rw [horizontal_proximity_iff p s v t hv, ← taumod_quad_eval p s v t,
            quad_le_zero_iff ha_pos]
          constructor
          · rintro (⟨_, hlo, hhi⟩ | ⟨_, _, _, _, hlo, hhi⟩)
            · exact ⟨le_trans hord.1 hlo, hhi⟩
            · exact ⟨hlo, le_trans hhi hord.2.2⟩
          · rintro ⟨hlo, hhi⟩
            by_cases hprox : thetaD p s v (-1) ≤ t
            · exact Or.inl ⟨hd, hprox, hhi⟩
            · have hout : p.distance ^ 2 < sqNorm (s + t • v) := by
                by_contra hle
                exact hprox ((horizontal_proximity_iff p s v t hv).mp (le_of_not_gt hle)).2.1
              have ht_lt_tca : t < horizontalTCA s v := lt_of_lt_of_le (lt_of_not_ge hprox) hk.1
              have hdt : dot (s + t • v) v ≤ 0 := ((dot_advance_neg_iff s v t hv).mpr ht_lt_tca).le
              exact Or.inr ⟨hout, hdot, hdt, hdiscr, hlo, le_trans ht_lt_tca.le hord.2.1⟩
        · rw [ite_eq_right hd]
          have hd_lt : horizontalDelta p s v < 0 := lt_of_not_ge hd
          have hr1_lt : quadRoot (taumodA v) (taumodB p s v) (taumodC p s v) 1 <
              horizontalTCA s v := taumod_root_lt_tca_of_delta_neg p s v hv hd_lt hdiscr
          rw [horizontal_proximity_iff p s v t hv, ← taumod_quad_eval p s v t,
            quad_le_zero_iff ha_pos]
          constructor
          · rintro (⟨hd', _, _⟩ | ⟨_, _, _, _, hlo, hhi⟩)
            · linarith
            · exact ⟨hlo, hhi⟩
          · rintro ⟨hlo, hhi⟩
            have hout : p.distance ^ 2 < sqNorm (s + t • v) := by
              by_contra hle
              have := ((horizontal_proximity_iff p s v t hv).mp (le_of_not_gt hle)).1
              linarith
            have ht_lt : t < horizontalTCA s v := lt_of_le_of_lt hhi hr1_lt
            have hdt : dot (s + t • v) v ≤ 0 := ((dot_advance_neg_iff s v t hv).mpr ht_lt).le
            exact Or.inr ⟨hout, hdot, hdt, hdiscr, hlo, hhi⟩

/-- Unbounded characterization of `horizontalWCVTaumod` for nonzero relative velocity. -/
theorem horizontal_taumod_unbounded (p : HorizontalThresholds) (s v : Vec2)
    (t : ℝ) (hv : v ≠ 0) :
    horizontalWCVTaumod p (s + t • v) v ↔
      0 ≤ horizontalDelta p s v ∧
      quadRoot (taumodA v) (taumodB p s v) (taumodC p s v) (-1) ≤ t ∧
      t ≤ thetaD p s v 1 := by
  have ha_pos : 0 < taumodA v := sqNorm_pos hv
  rw [horizontal_WCV_taumod_rew, horizontal_proximity_iff p s v t hv,
    dot_advance_neg_iff s v t hv, closest_point_advance s v t hv,
    ← horizontalDelta_nonneg_iff p s v hv]
  have hk := thetaD_brackets_tca p s v hv
  constructor
  · rintro (⟨hd, hlo, hhi⟩ | ⟨ht_lt, hd, htau⟩)
    · have hord := taumod_roots_order p s v hv hd
      exact ⟨hd, le_trans hord.1 hlo, hhi⟩
    · have hdt : dot (s + t • v) v < 0 := (dot_advance_neg_iff s v t hv).mpr ht_lt
      rw [tau_mod_eq p (s + t • v) v (ne_of_lt hdt)] at htau
      unfold tauModDef at htau
      rw [div_le_iff_of_neg hdt] at htau
      have hq : taumodA v * t ^ 2 + taumodB p s v * t + taumodC p s v ≤ 0 := by
        rw [taumod_quad_eval]
        linarith
      have hroots := (quad_le_zero_iff ha_pos).mp hq
      exact ⟨hd, hroots.2.1, le_trans ht_lt.le hk.2⟩
  · rintro ⟨hd, hlo, hhi⟩
    have hord := taumod_roots_order p s v hv hd
    by_cases hprox : thetaD p s v (-1) ≤ t
    · exact Or.inl ⟨hd, hprox, hhi⟩
    · have ht_lt : t < horizontalTCA s v := lt_of_lt_of_le (lt_of_not_ge hprox) hk.1
      have hdt : dot (s + t • v) v < 0 := (dot_advance_neg_iff s v t hv).mpr ht_lt
      have hdiscr := taumod_discr_nonneg_of_delta p s v hd
      have hq : taumodA v * t ^ 2 + taumodB p s v * t + taumodC p s v ≤ 0 :=
        (quad_le_zero_iff ha_pos).mpr ⟨hdiscr, hlo, le_trans ht_lt.le hord.2.1⟩
      rw [taumod_quad_eval] at hq
      have htau : tauMod p (s + t • v) v ≤ p.time := by
        rw [tau_mod_eq p (s + t • v) v (ne_of_lt hdt)]
        unfold tauModDef
        rw [div_le_iff_of_neg hdt]
        linarith
      exact Or.inr ⟨ht_lt, hd, htau⟩

theorem horizontalWCVTaumod_zero_velocity (p : HorizontalThresholds) (s : Vec2) :
    horizontalWCVTaumod p s 0 ↔ sqNorm s ≤ p.distance ^ 2 := by
  rw [horizontal_WCV_taumod_rew]
  simp

theorem horizontal_taumod_no_future_nonneg_dot (p : HorizontalThresholds) (s v : Vec2)
    (t : ℝ) (ht : 0 ≤ t) (hout : ¬ sqNorm s ≤ p.distance ^ 2) (hb : 0 ≤ dot s v) :
    ¬ horizontalWCVTaumod p (s + t • v) v := by
  rw [horizontal_WCV_taumod_rew]
  have hgrowth := mul_nonneg (by linarith : 0 ≤ 2 * t) hb
  have hquad := mul_nonneg (sq_nonneg t) (sqNorm_nonneg v)
  have hdot := mul_nonneg ht (sqNorm_nonneg v)
  rintro (h | h)
  · rw [sqNorm_advance] at h
    linarith
  · rw [dot_advance] at h
    linarith [h.1]

/-- Literal endpoint translation of PVS `horizontal_WCV_taumod_interval`. -/
noncomputable def horizontalTaumodRawInterval (p : HorizontalThresholds) (T : ℝ)
    (s v : Vec2) : ℝ × ℝ :=
  let a := taumodA v
  let b := taumodB p s v
  let c := taumodC p s v
  if a = 0 ∧ sqNorm s ≤ p.distance ^ 2 then (0, T)
  else if sqNorm s ≤ p.distance ^ 2 then (0, min T (thetaD p s v 1))
  else if 0 ≤ dot s v ∨ discr a b c < 0 then (T, 0)
  else if 0 ≤ horizontalDelta p s v ∧ quadRoot a b c (-1) ≤ T then
    (max 0 (quadRoot a b c (-1)), min T (thetaD p s v 1))
  else (T, 0)

/-- Exact warning membership for the literal PVS `horizontal_WCV_taumod_interval` algorithm. -/
theorem horizontal_taumod_raw_def (p : HorizontalThresholds) (T : ℝ) (hT : 0 < T)
    (s v : Vec2) (t : ℝ) (ht : 0 ≤ t ∧ t ≤ T) :
    horizontalWCVTaumod p (s + t • v) v ↔
      (horizontalTaumodRawInterval p T s v).1 ≤ t ∧
      t ≤ (horizontalTaumodRawInterval p T s v).2 := by
  classical
  have hempty : ¬ (T ≤ t ∧ t ≤ 0) := by rintro ⟨h₁, h₂⟩; linarith
  by_cases hv : v = 0
  · subst v
    by_cases hs : sqNorm s ≤ p.distance ^ 2
    · simp [horizontalTaumodRawInterval, taumodA, hs, horizontalWCVTaumod_zero_velocity,
        ht.1, ht.2]
    · simp [horizontalTaumodRawInterval, taumodA, hs, horizontalWCVTaumod_zero_velocity, hempty]
  · have ha_ne : taumodA v ≠ 0 := ne_of_gt (sqNorm_pos hv)
    unfold horizontalTaumodRawInterval
    dsimp only
    rw [ite_eq_right (fun h => ha_ne h.1)]
    by_cases hs : sqNorm s ≤ p.distance ^ 2
    · rw [ite_eq_left hs, horizontal_taumod_unbounded p s v t hv]
      have hzero := (horizontal_proximity_iff p s v 0 hv).mp (by simpa using hs)
      have hord := taumod_roots_order p s v hv hzero.1
      have hlo : quadRoot (taumodA v) (taumodB p s v) (taumodC p s v) (-1) ≤ 0 :=
        le_trans hord.1 hzero.2.1
      change (_ ∧ _ ∧ _) ↔ 0 ≤ t ∧ t ≤ min T (thetaD p s v 1)
      rw [le_min_iff]
      constructor
      · rintro ⟨_, _, hhi⟩; exact ⟨ht.1, ht.2, hhi⟩
      · rintro ⟨_, _, hhi⟩; exact ⟨hzero.1, le_trans hlo ht.1, hhi⟩
    · rw [ite_eq_right hs]
      by_cases hbad : 0 ≤ dot s v ∨ discr (taumodA v) (taumodB p s v) (taumodC p s v) < 0
      · rw [ite_eq_left hbad]
        apply iff_of_false _ hempty
        rcases hbad with hb | hdn
        · exact horizontal_taumod_no_future_nonneg_dot p s v t ht.1 hs hb
        · rw [horizontal_taumod_unbounded p s v t hv]
          rintro ⟨hd, _, _⟩
          have := taumod_discr_nonneg_of_delta p s v hd
          linarith
      · rw [ite_eq_right hbad]
        by_cases hhit : 0 ≤ horizontalDelta p s v ∧
            quadRoot (taumodA v) (taumodB p s v) (taumodC p s v) (-1) ≤ T
        · rw [ite_eq_left hhit, horizontal_taumod_unbounded p s v t hv]
          change (_ ∧ _ ∧ _) ↔
            max 0 (quadRoot (taumodA v) (taumodB p s v) (taumodC p s v) (-1)) ≤ t ∧
            t ≤ min T (thetaD p s v 1)
          rw [max_le_iff, le_min_iff]
          constructor
          · rintro ⟨_, hlo, hhi⟩; exact ⟨⟨ht.1, hlo⟩, ht.2, hhi⟩
          · rintro ⟨⟨_, hlo⟩, _, hhi⟩; exact ⟨hhit.1, hlo, hhi⟩
        · rw [ite_eq_right hhit]
          apply iff_of_false _ hempty
          rw [horizontal_taumod_unbounded p s v t hv]
          rintro ⟨hd, hlo, _⟩
          exact hhit ⟨hd, le_trans hlo ht.2⟩

/-- Subtype bounds proving both endpoints lie in `[0, T]`. -/
theorem horizontal_taumod_raw_bounds (p : HorizontalThresholds) (T : ℝ) (hT : 0 < T)
    (s v : Vec2) :
    (0 ≤ (horizontalTaumodRawInterval p T s v).1 ∧
      (horizontalTaumodRawInterval p T s v).1 ≤ T) ∧
    (0 ≤ (horizontalTaumodRawInterval p T s v).2 ∧
      (horizontalTaumodRawInterval p T s v).2 ≤ T) := by
  classical
  by_cases hv : v = 0
  · subst v
    by_cases hs : sqNorm s ≤ p.distance ^ 2 <;>
      simp [horizontalTaumodRawInterval, taumodA, hs, hT.le]
  · have ha_ne : taumodA v ≠ 0 := ne_of_gt (sqNorm_pos hv)
    unfold horizontalTaumodRawInterval
    dsimp only
    rw [ite_eq_right (fun h => ha_ne h.1)]
    by_cases hs : sqNorm s ≤ p.distance ^ 2
    · rw [ite_eq_left hs]
      have hzero := (horizontal_proximity_iff p s v 0 hv).mp (by simpa using hs)
      exact ⟨⟨le_rfl, hT.le⟩, ⟨le_min hT.le hzero.2.2, min_le_left _ _⟩⟩
    · rw [ite_eq_right hs]
      by_cases hbad : 0 ≤ dot s v ∨ discr (taumodA v) (taumodB p s v) (taumodC p s v) < 0
      · rw [ite_eq_left hbad]
        exact ⟨⟨hT.le, le_rfl⟩, ⟨le_rfl, hT.le⟩⟩
      · rw [ite_eq_right hbad]
        have hdot : dot s v < 0 := lt_of_not_ge (not_or.mp hbad).1
        by_cases hhit : 0 ≤ horizontalDelta p s v ∧
            quadRoot (taumodA v) (taumodB p s v) (taumodC p s v) (-1) ≤ T
        · rw [ite_eq_left hhit]
          have hk : 0 ≤ horizontalTCA s v := by
            rw [← tcpa_eq_horizontalTCA]
            exact (tcpa_pos_of_converging hdot).le
          have hx := le_trans hk (thetaD_brackets_tca p s v hv).2
          exact ⟨⟨le_max_left _ _, max_le hT.le hhit.2⟩,
            ⟨le_min hT.le hx, min_le_left _ _⟩⟩
        · rw [ite_eq_right hhit]
          exact ⟨⟨hT.le, le_rfl⟩, ⟨le_rfl, hT.le⟩⟩

/-- Typed translation of PVS `horizontal_WCV_taumod_interval`. -/
noncomputable def horizontalTaumodInterval (p : HorizontalThresholds) (T : PositiveHorizon)
    (s v : Vec2) : EntryExit (Lookahead.fromZero T) :=
  let r := horizontalTaumodRawInterval p T.val s v
  let hb := horizontal_taumod_raw_bounds p T.val T.property s v
  ⟨r.1, r.2, hb.1, hb.2⟩

/-- Port of PVS `horizontal_WCV_taumod_interval_def`. -/
theorem horizontal_WCV_taumod_interval_def (p : HorizontalThresholds) (T : PositiveHorizon)
    (s v : Vec2) (t : ℝ) (ht : 0 ≤ t ∧ t ≤ T.val) :
    horizontalWCVTaumod p (s + t • v) v ↔ (horizontalTaumodInterval p T s v).Mem t :=
  horizontal_taumod_raw_def p T.val T.property s v t ht

/-- Port of PVS `horizontal_WCV_taumod_interval_correct`. -/
theorem horizontal_WCV_taumod_interval_correct (p : HorizontalThresholds) :
    horizontalIntervalCorrect p (taumodTimeVariable p) (horizontalTaumodInterval p) := by
  intro T s v t ht
  exact horizontal_WCV_taumod_interval_def p T s v t ht

/-- Port of PVS `horizontal_WCV_taumod_interval_sound`. -/
theorem horizontal_WCV_taumod_interval_sound (p : HorizontalThresholds) :
    horizontalIntervalSound p (taumodTimeVariable p) (horizontalTaumodInterval p) :=
  horizontal_interval_correct_is_sound p (taumodTimeVariable p) (horizontalTaumodInterval p)
    (horizontal_WCV_taumod_interval_correct p)

/-- Translation of PVS `horizontal_WCV_taumod_interval_rew` via `RA2DInterval`. -/
noncomputable def horizontalTaumodIntervalRew (p : HorizontalThresholds) (T : PositiveHorizon)
    (s v : Vec2) : ℝ × ℝ :=
  let r := RA2DInterval p 0 T.val s v 0 0
  if T.val < r.1 ∨ r.2 < 0 ∨ r.2 < r.1 ∨ horizontalDelta p s v < 0 then (T.val, 0)
  else (max 0 r.1, min T.val r.2)

/-- Port of PVS `horizontal_WCV_taumod_interval_eq`. -/
theorem horizontal_WCV_taumod_interval_eq (p : HorizontalThresholds) (T : PositiveHorizon)
    (s v : Vec2) :
    ((horizontalTaumodInterval p T s v).entry, (horizontalTaumodInterval p T s v).exit) =
      horizontalTaumodIntervalRew p T s v := by
  classical
  have hT : 0 < T.val := T.property
  change horizontalTaumodRawInterval p T.val s v = horizontalTaumodIntervalRew p T s v
  unfold horizontalTaumodRawInterval horizontalTaumodIntervalRew RA2DInterval
  dsimp only
  simp only [sub_zero]
  by_cases hv : v = 0
  · subst v
    have ha0 : taumodA (0 : Vec2) = 0 := by simp [taumodA]
    have hdelta0 : horizontalDelta p s 0 = 0 := by
      simp [horizontalDelta, det, sqNorm, dot]
    by_cases hs : sqNorm s ≤ p.distance ^ 2
    · have h1 : taumodA (0 : Vec2) = 0 ∧ sqNorm s ≤ p.distance ^ 2 := ⟨ha0, hs⟩
      rw [ite_eq_left h1, ite_eq_left h1]
      have hcond : ¬ (T.val < 0 ∨ T.val < 0 ∨ T.val < 0 ∨ horizontalDelta p s 0 < 0) := by
        rw [hdelta0]
        rintro (h | h | h | h) <;> linarith
      rw [ite_eq_right hcond]
      simp
    · have h1 : ¬ (taumodA (0 : Vec2) = 0 ∧ sqNorm s ≤ p.distance ^ 2) := fun h => hs h.2
      have hdot0 : dot s 0 = 0 := dot_zero_right s
      have hbad : 0 ≤ dot s 0 ∨
          discr (taumodA (0 : Vec2)) (taumodB p s 0) (taumodC p s 0) < 0 :=
        Or.inl (by linarith)
      rw [ite_eq_right h1, ite_eq_right h1, ite_eq_right hs, ite_eq_right hs,
        ite_eq_left hbad, ite_eq_left hbad]
      have hcond : T.val < T.val + 1 ∨ (0 : ℝ) < 0 ∨ (0 : ℝ) < T.val + 1 ∨
          horizontalDelta p s 0 < 0 := Or.inl (by linarith)
      rw [ite_eq_left hcond]
  · have ha_ne : taumodA v ≠ 0 := ne_of_gt (sqNorm_pos hv)
    have h1 : ¬ (taumodA v = 0 ∧ sqNorm s ≤ p.distance ^ 2) := fun h => ha_ne h.1
    rw [ite_eq_right h1, ite_eq_right h1]
    by_cases hs : sqNorm s ≤ p.distance ^ 2
    · rw [ite_eq_left hs, ite_eq_left hs, quadRoot_proximity_eq_thetaD]
      have hzero := (horizontal_proximity_iff p s v 0 hv).mp (by simpa using hs)
      have hcond : ¬ (T.val < 0 ∨ thetaD p s v 1 < 0 ∨ thetaD p s v 1 < 0 ∨
          horizontalDelta p s v < 0) := by
        rintro (h | h | h | h) <;> linarith [hzero.1, hzero.2.2]
      rw [ite_eq_right hcond]
      simp
    · rw [ite_eq_right hs, ite_eq_right hs]
      by_cases hbad : 0 ≤ dot s v ∨ discr (taumodA v) (taumodB p s v) (taumodC p s v) < 0
      · rw [ite_eq_left hbad, ite_eq_left hbad]
        have hcond : T.val < T.val + 1 ∨ (0 : ℝ) < 0 ∨ (0 : ℝ) < T.val + 1 ∨
            horizontalDelta p s v < 0 := Or.inl (by linarith)
        rw [ite_eq_left hcond]
      · rw [ite_eq_right hbad, ite_eq_right hbad]
        have hdot : dot s v < 0 := lt_of_not_ge (not_or.mp hbad).1
        by_cases hd : 0 ≤ horizontalDelta p s v
        · rw [ite_eq_left hd]
          have hord := taumod_roots_order p s v hv hd
          have hk := thetaD_brackets_tca p s v hv
          have htca_pos : 0 < horizontalTCA s v := by
            rw [← tcpa_eq_horizontalTCA]
            exact tcpa_pos_of_converging hdot
          have htheta_pos : 0 < thetaD p s v 1 := lt_of_lt_of_le htca_pos hk.2
          have hr_le_theta : quadRoot (taumodA v) (taumodB p s v) (taumodC p s v) (-1) ≤
              thetaD p s v 1 :=
            le_trans hord.1 (le_trans hk.1 hk.2)
          by_cases hleT : quadRoot (taumodA v) (taumodB p s v) (taumodC p s v) (-1) ≤ T.val
          · have hhit : 0 ≤ horizontalDelta p s v ∧
                quadRoot (taumodA v) (taumodB p s v) (taumodC p s v) (-1) ≤ T.val := ⟨hd, hleT⟩
            have hcond : ¬ (T.val < quadRoot (taumodA v) (taumodB p s v) (taumodC p s v) (-1) ∨
                thetaD p s v 1 < 0 ∨
                thetaD p s v 1 < quadRoot (taumodA v) (taumodB p s v) (taumodC p s v) (-1) ∨
                horizontalDelta p s v < 0) := by
              rintro (h | h | h | h) <;> linarith
            rw [ite_eq_left hhit, ite_eq_right hcond]
          · have hgtT : T.val < quadRoot (taumodA v) (taumodB p s v) (taumodC p s v) (-1) :=
              lt_of_not_ge hleT
            have hnhit : ¬ (0 ≤ horizontalDelta p s v ∧
                quadRoot (taumodA v) (taumodB p s v) (taumodC p s v) (-1) ≤ T.val) :=
              fun h => hleT h.2
            have hcond : T.val < quadRoot (taumodA v) (taumodB p s v) (taumodC p s v) (-1) ∨
                thetaD p s v 1 < 0 ∨
                thetaD p s v 1 < quadRoot (taumodA v) (taumodB p s v) (taumodC p s v) (-1) ∨
                horizontalDelta p s v < 0 := Or.inl hgtT
            rw [ite_eq_right hnhit, ite_eq_left hcond]
        · rw [ite_eq_right hd]
          have hd_lt : horizontalDelta p s v < 0 := lt_of_not_ge hd
          have hnhit : ¬ (0 ≤ horizontalDelta p s v ∧
              quadRoot (taumodA v) (taumodB p s v) (taumodC p s v) (-1) ≤ T.val) :=
            fun h => hd h.1
          have hcond : T.val < quadRoot (taumodA v) (taumodB p s v) (taumodC p s v) (-1) ∨
              quadRoot (taumodA v) (taumodB p s v) (taumodC p s v) 1 < 0 ∨
              quadRoot (taumodA v) (taumodB p s v) (taumodC p s v) 1 <
                quadRoot (taumodA v) (taumodB p s v) (taumodC p s v) (-1) ∨
              horizontalDelta p s v < 0 := Or.inr (Or.inr (Or.inr hd_lt))
          rw [ite_eq_right hnhit, ite_eq_left hcond]

/-- Port of PVS `horizontal_WCV_taumod_interval_rew_def`. -/
theorem horizontal_WCV_taumod_interval_rew_def (p : HorizontalThresholds) (T : PositiveHorizon)
    (s v : Vec2) (t : ℝ) (ht : 0 ≤ t ∧ t ≤ T.val) :
    horizontalWCVTaumod p (s + t • v) v ↔
      (horizontalTaumodIntervalRew p T s v).1 ≤ t ∧
      t ≤ (horizontalTaumodIntervalRew p T s v).2 := by
  rw [← horizontal_WCV_taumod_interval_eq p T s v]
  exact horizontal_WCV_taumod_interval_def p T s v t ht

/-- Port of PVS `WCV_inclusion.taumod_le_tcpa`. -/
theorem taumod_le_tcpa (p : HorizontalThresholds) :
    timeVariableLE p (taumodTimeVariable p) tcpaTimeVariable := by
  intro s v hp
  have hv : v ≠ 0 := velocity_ne_zero_of_dot_ne_zero (ne_of_lt hp.1)
  have hmiss : sqNorm (s + horizontalTCA s v • v) ≤ p.distance ^ 2 := by
    simpa only [tcpa_eq_horizontalTCA] using hp.2.2
  have hd : 0 ≤ horizontalDelta p s v := (horizontalDelta_nonneg_iff p s v hv).mpr hmiss
  change taumod p s v ≤ tcpa s v
  simp only [taumod, hp.1, ↓reduceIte, tcpa_eq_horizontalTCA]
  rw [← tau_mod_eq p s v (ne_of_lt hp.1)]
  exact tau_mod_tca p s v hd hp.1

/-- Derived existential detection corollary for `horizontalTaumodInterval`. -/
theorem horizontal_taumod_detection_correct (p : HorizontalThresholds) (T : PositiveHorizon)
    (s v : Vec2) :
    (horizontalTaumodInterval p T s v).Nonempty ↔
      ∃ t : ℝ, (0 ≤ t ∧ t ≤ T.val) ∧ horizontalWCVTaumod p (s + t • v) v := by
  rw [EntryExit.nonempty_def]
  change (∃ t, 0 ≤ t ∧ t ≤ T.val ∧ (horizontalTaumodInterval p T s v).Mem t) ↔ _
  constructor
  · rintro ⟨t, h₀, hT, hm⟩
    exact ⟨t, ⟨h₀, hT⟩, (horizontal_WCV_taumod_interval_def p T s v t ⟨h₀, hT⟩).mpr hm⟩
  · rintro ⟨t, ht, hw⟩
    exact ⟨t, ht.1, ht.2, (horizontal_WCV_taumod_interval_def p T s v t ht).mp hw⟩

end Daidalus

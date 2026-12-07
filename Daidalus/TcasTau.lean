module

public import Daidalus.HorizontalTaumod

@[expose] public section

/-!
# TCAS II tau: monotonicity and minimum of `tau_current`

Independent real-valued translation of the remaining named lemmas of NASA DAIDALUS
`PVS/TCASII/tcas_tau.pvs`. The theory parameter `DMOD : posreal` is
`HorizontalThresholds.distance` (the time threshold `p.time` is not used by this theory).
See `SOURCE_MAP.md` and `NOTICE.md`.

Conventions: PVS `Delta[DMOD](s,v)` is `horizontalDelta p s v`; PVS subtypes of function
arguments (`vi /= vo`, `Delta <= 0`, nonzero dot product) become explicit hypotheses; the
Lean definitions are total (division by zero is `0`, `Real.sqrt` of a negative is `0`), and the
hypotheses ensure the PVS domain conditions hold wherever the statements use them.
-/

namespace Daidalus

/-- PVS `tcas_tau.dot_at(so,vo,si,vi)(r) = ((so-si)+r*(vo-vi))*(vo-vi)`. -/
def dotAt (so vo si vi : Vec2) (r : ℝ) : ℝ :=
  dot ((so - si) + r • (vo - vi)) (vo - vi)

/-- PVS `tcas_tau.dot_at_neg?(so,vo,si,vi)`, as the set `{r | dot_at(r) < 0}`. -/
def dotAtNeg (so vo si vi : Vec2) : Set ℝ := {r | dotAt so vo si vi r < 0}

/-- PVS `analysis@deriv_domain_def.deriv_domain?[T]` for `T ⊆ ℝ`, transcribed verbatim:
`FORALL (e: posreal, x:T): EXISTS (y: {u: nzreal | T_pred(u + x)}): abs(y) < e`. -/
def DerivDomain (S : Set ℝ) : Prop :=
  ∀ e : ℝ, 0 < e → ∀ x ∈ S, ∃ y : ℝ, y ≠ 0 ∧ x + y ∈ S ∧ |y| < e

/-- PVS `analysis@deriv_domain_def.not_one_element?[T]`: `FORALL (x: T): EXISTS (y: T): x /= y`. -/
def NotOneElement (S : Set ℝ) : Prop := ∀ x ∈ S, ∃ y ∈ S, x ≠ y

theorem dotAt_eq (so vo si vi : Vec2) (r : ℝ) :
    dotAt so vo si vi r = dot (so - si) (vo - vi) + r * sqNorm (vo - vi) :=
  dot_advance _ _ _

/-- Port of PVS `tcas_tau.dot_at_neg_deriv_domain`. -/
theorem dot_at_neg_deriv_domain (so vo si vi : Vec2) :
    DerivDomain (dotAtNeg so vo si vi) := by
  intro e he x hx
  have hx' : dotAt so vo si vi x < 0 := hx
  have ha := sqNorm_nonneg (vo - vi)
  refine ⟨-(e / 2), neg_ne_zero.mpr (by positivity), ?_, ?_⟩
  · show dotAt so vo si vi (x + -(e / 2)) < 0
    rw [dotAt_eq] at hx' ⊢
    nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ e / 2) ha]
  · rw [abs_neg, abs_of_pos (by positivity)]
    linarith

/-- Port of PVS `tcas_tau.dot_at_neg_not_one_element`. -/
theorem dot_at_neg_not_one_element (so vo si vi : Vec2) :
    NotOneElement (dotAtNeg so vo si vi) := by
  intro x hx
  have hx' : dotAt so vo si vi x < 0 := hx
  have ha := sqNorm_nonneg (vo - vi)
  refine ⟨x - 1, ?_, by linarith⟩
  show dotAt so vo si vi (x - 1) < 0
  rw [dotAt_eq] at hx' ⊢
  nlinarith

/-! ### Shift algebra -/

theorem horizontalDelta_shift (p : HorizontalThresholds) (s v : Vec2) (t : ℝ) :
    horizontalDelta p (s + t • v) v = horizontalDelta p s v := by
  rw [horizontalDelta_equiv, horizontalDelta_equiv, sqNorm_advance, dot_advance]
  ring

theorem tauCurrent_shift (p : HorizontalThresholds) (so vo si vi : Vec2) (t : ℝ) :
    tauCurrent p (so + t • vo) vo (si + t • vi) vi =
      tauModDef p ((so - si) + t • (vo - vi)) (vo - vi) := by
  unfold tauCurrent
  rw [relative_advance]

/-- Difference of the shifted `tau` values:
`tau(t1) - tau(t2) = (t2-t1) * (w1*w2 + Delta) / (w1*w2)` with `wi = dot(s + ti v, v)`. -/
theorem tauModDef_shift_sub (p : HorizontalThresholds) (s v : Vec2) (t1 t2 : ℝ)
    (h1 : dot (s + t1 • v) v ≠ 0) (h2 : dot (s + t2 • v) v ≠ 0) :
    tauModDef p (s + t1 • v) v - tauModDef p (s + t2 • v) v =
      (t2 - t1) * (dot (s + t1 • v) v * dot (s + t2 • v) v + horizontalDelta p s v) /
        (dot (s + t1 • v) v * dot (s + t2 • v) v) := by
  unfold tauModDef
  rw [horizontalDelta_equiv]
  simp only [dot_advance, sqNorm_advance] at h1 h2 ⊢
  rw [div_sub_div _ _ h1 h2]
  congr 1
  ring

/-- `a * (|s'|^2 - D^2) = w^2 - Delta`, with `w = dot(s', v)`. -/
theorem sqNorm_sub_mul (p : HorizontalThresholds) (s v : Vec2) :
    sqNorm v * (sqNorm s - p.distance ^ 2) =
      (dot s v) ^ 2 - horizontalDelta p s v := by
  rw [horizontalDelta_equiv]; ring

/-- `tau <= TAU` iff the quadratic `|s'|^2 + TAU*(s'.v) - D^2 <= 0`, when `s'.v < 0`. -/
theorem tauModDef_le_iff (p : HorizontalThresholds) (s v : Vec2) (hw : dot s v < 0) :
    tauModDef p s v ≤ p.time ↔ sqNorm s + p.time * dot s v - p.distance ^ 2 ≤ 0 := by
  unfold tauModDef
  rw [div_le_iff_of_neg hw]
  constructor <;> intro h <;> linarith

/-! ### `tau_current_min_unbounded` and the nominal time -/

/-- PVS `tcas_tau.tau_current_min_unbounded`; the PVS subtype
`vi /= vo AND Delta[DMOD](so-si,vo-vi) <= 0` is carried by hypotheses of the lemmas. -/
noncomputable def tauCurrentMinUnbounded (p : HorizontalThresholds) (so vo si vi : Vec2) : ℝ :=
  2 * Real.sqrt (-horizontalDelta p (so - si) (vo - vi)) / sqNorm (vo - vi)

/-- PVS `tcas_tau.unbounded_nominal_tau`; the PVS subtype `vi /= vo` is carried by hypotheses. -/
noncomputable def unboundedNominalTau (so vo si vi : Vec2) (r : ℝ) : ℝ :=
  -(dot (so - si) (vo - vi)) / sqNorm (vo - vi) - r / 2

theorem unboundedNominalTau_mul (so vo si vi : Vec2) (hv : vo - vi ≠ 0) (q : ℝ) :
    unboundedNominalTau so vo si vi q * sqNorm (vo - vi) =
      -dot (so - si) (vo - vi) - q / 2 * sqNorm (vo - vi) := by
  have ha := sqNorm_pos hv
  unfold unboundedNominalTau
  field_simp

/-- PVS `tcas_tau.tau_current_at_numerator`. -/
noncomputable def tauCurrentAtNumerator (p : HorizontalThresholds) (so vo si vi : Vec2)
    (tr : ℝ) : ℝ :=
  sqNorm ((so - si) + tr • (vo - vi)) - p.distance ^ 2

/-- PVS `tcas_tau.tau_current_at_denominator`. -/
noncomputable def tauCurrentAtDenominator (so vo si vi : Vec2) (tr : ℝ) : ℝ :=
  -dotAt so vo si vi tr

/-- PVS `tcas_tau.tau_current_at` (pointwise quotient of numerator and denominator). -/
noncomputable def tauCurrentAt (p : HorizontalThresholds) (so vo si vi : Vec2) (tr : ℝ) : ℝ :=
  tauCurrentAtNumerator p so vo si vi tr / tauCurrentAtDenominator so vo si vi tr

/-- Port of PVS `tcas_tau.tau_current_min_unbounded_def`. -/
theorem tau_current_min_unbounded_def (p : HorizontalThresholds) (so vo si vi : Vec2)
    (hvi : vi ≠ vo) :
    let s := so - si
    let v := vo - vi
    horizontalDelta p s v ≤ 0 →
    ∀ tr : ℝ, dot (s + tr • v) v < 0 ∧ p.distance ≤ norm2 (s + tr • v) →
      tauCurrent p (so + tr • vo) vo (si + tr • vi) vi ≥
        tauCurrentMinUnbounded p so vo si vi := by
  intro s v hD tr ⟨hw, _⟩
  have hv : v ≠ 0 := sub_ne_zero.mpr hvi.symm
  have ha := sqNorm_pos hv
  rw [tauCurrent_shift]
  have hid := sqNorm_sub_mul p (s + tr • v) v
  rw [horizontalDelta_shift] at hid
  set σ := Real.sqrt (-horizontalDelta p s v) with hσ
  have hσ2 : σ ^ 2 = -horizontalDelta p s v := Real.sq_sqrt (by linarith)
  have hσ0 : 0 ≤ σ := Real.sqrt_nonneg _
  unfold tauCurrentMinUnbounded
  change 2 * σ / sqNorm v ≤ _
  unfold tauModDef
  rw [le_div_iff_of_neg hw, div_mul_eq_mul_div, le_div_iff₀ ha]
  nlinarith [sq_nonneg (dot (s + tr • v) v + σ)]

/-- Port of PVS `tcas_tau.tau_current_at_Delta_0`. -/
theorem tau_current_at_Delta_0 (p : HorizontalThresholds) (so vo si vi : Vec2)
    (hvi : vi ≠ vo) :
    let s := so - si
    let v := vo - vi
    horizontalDelta p s v = 0 ∧ dot s v < 0 →
    ∀ r : ℝ, r ∈ dotAtNeg so vo si vi →
      tauCurrentAt p so vo si vi r = (-dot s v) / sqNorm v - r := by
  intro s v ⟨hD, _⟩ r hr
  have hv : v ≠ 0 := sub_ne_zero.mpr hvi.symm
  have ha := sqNorm_pos hv
  have hr' : dotAt so vo si vi r < 0 := hr
  have hid := sqNorm_sub_mul p (s + r • v) v
  rw [horizontalDelta_shift, hD] at hid
  have hdot : dotAt so vo si vi r = dot (s + r • v) v := rfl
  unfold tauCurrentAt tauCurrentAtNumerator tauCurrentAtDenominator
  rw [hdot] at hr' ⊢
  have hne : -dot (s + r • v) v ≠ 0 := by linarith
  change (sqNorm (s + r • v) - p.distance ^ 2) / -dot (s + r • v) v = _
  rw [div_eq_iff hne]
  have hd2 : dot (s + r • v) v = dot s v + r * sqNorm v := dot_advance s v r
  field_simp
  rw [hd2] at hid ⊢
  nlinarith [hid]

/-- Port of PVS `tcas_tau.nom_tau_dot_lt` (PVS variable `p : posreal`). -/
theorem nom_tau_dot_lt (so vo si vi : Vec2) (hv : vo - vi ≠ 0) (q : ℝ) (hq : 0 < q) :
    let s := so - si
    let v := vo - vi
    let tr := unboundedNominalTau so vo si vi q
    dot (s + tr • v) v < 0 := by
  intro s v tr
  have ha := sqNorm_pos hv
  rw [dot_advance]
  have : tr * sqNorm v = -dot s v - q / 2 * sqNorm v := unboundedNominalTau_mul so vo si vi hv q
  nlinarith

/-- Port of PVS `tcas_tau.tau_current_min_unbounded_attained`. -/
theorem tau_current_min_unbounded_attained (p : HorizontalThresholds) (so vo si vi : Vec2)
    (hvi : vi ≠ vo) :
    let s := so - si
    let v := vo - vi
    horizontalDelta p s v < 0 →
    let r := tauCurrentMinUnbounded p so vo si vi
    0 < r ∧
      let tr := unboundedNominalTau so vo si vi r
      dot (s + tr • v) v < 0 ∧
        tauCurrent p (so + tr • vo) vo (si + tr • vi) vi =
          tauCurrentMinUnbounded p so vo si vi := by
  intro s v hD r
  have hv : v ≠ 0 := sub_ne_zero.mpr hvi.symm
  have ha := sqNorm_pos hv
  set σ := Real.sqrt (-horizontalDelta p s v) with hσ
  have hσ2 : σ ^ 2 = -horizontalDelta p s v := Real.sq_sqrt (by linarith)
  have hσpos : 0 < σ := Real.sqrt_pos.mpr (by linarith)
  have hr : r = 2 * σ / sqNorm v := rfl
  have hrpos : 0 < r := by rw [hr]; positivity
  refine ⟨hrpos, ?_⟩
  intro tr
  have hw : dot (s + tr • v) v = -σ := by
    rw [dot_advance]
    have : tr * sqNorm v = -dot s v - r / 2 * sqNorm v :=
      unboundedNominalTau_mul so vo si vi hv r
    have h2 : r * sqNorm v = 2 * σ := by rw [hr]; field_simp
    nlinarith
  refine ⟨by rw [hw]; linarith, ?_⟩
  rw [tauCurrent_shift]
  have hid := sqNorm_sub_mul p (s + tr • v) v
  rw [horizontalDelta_shift, hw] at hid
  change _ = r
  unfold tauModDef
  rw [hw, hr, div_eq_div_iff (by linarith) ha.ne']
  nlinarith [hid]

/-- Common comparison: for `w1, w2 < 0`, the sign of `tau(t1) - tau(t2)`. -/
theorem tau_cmp_aux (p : HorizontalThresholds) (s v : Vec2) (t1 t2 : ℝ) (_ht : t1 < t2)
    (h1 : dot (s + t1 • v) v < 0) (h2 : dot (s + t2 • v) v < 0) :
    tauModDef p (s + t1 • v) v - tauModDef p (s + t2 • v) v =
      (t2 - t1) * (dot (s + t1 • v) v * dot (s + t2 • v) v + horizontalDelta p s v) /
        (dot (s + t1 • v) v * dot (s + t2 • v) v) :=
  tauModDef_shift_sub p s v t1 t2 h1.ne h2.ne

/-- Port of PVS `tcas_tau.tau_current_decreasing_Delta_nonneg`. -/
theorem tau_current_decreasing_Delta_nonneg (p : HorizontalThresholds) (so vo si vi : Vec2)
    (t1 t2 : ℝ) (_hvi : vi ≠ vo) :
    let s := so - si
    let v := vo - vi
    horizontalDelta p s v ≥ 0 ∧ dot (s + t1 • v) v < 0 ∧ dot (s + t2 • v) v < 0 ∧ t1 < t2 →
      tauCurrent p (so + t1 • vo) vo (si + t1 • vi) vi >
        tauCurrent p (so + t2 • vo) vo (si + t2 • vi) vi := by
  intro s v ⟨hD, h1, h2, ht⟩
  rw [tauCurrent_shift, tauCurrent_shift]
  have hdiff := tau_cmp_aux p s v t1 t2 ht h1 h2
  have hpos : 0 < dot (s + t1 • v) v * dot (s + t2 • v) v := mul_pos_of_neg_of_neg h1 h2
  have : 0 < tauModDef p (s + t1 • v) v - tauModDef p (s + t2 • v) v := by
    rw [hdiff]
    apply div_pos _ hpos
    apply mul_pos (by linarith)
    linarith
  linarith

/-- Shared fact: `w(tr) = -sqrt(-Delta)` at the unbounded nominal time of the minimum. -/
theorem tau_min_point_dot (p : HorizontalThresholds) (so vo si vi : Vec2) (hvi : vi ≠ vo) :
    dot ((so - si) + unboundedNominalTau so vo si vi (tauCurrentMinUnbounded p so vo si vi) •
        (vo - vi)) (vo - vi) = -Real.sqrt (-horizontalDelta p (so - si) (vo - vi)) := by
  have hv : vo - vi ≠ 0 := sub_ne_zero.mpr hvi.symm
  have ha := sqNorm_pos hv
  have hr : tauCurrentMinUnbounded p so vo si vi =
      2 * Real.sqrt (-horizontalDelta p (so - si) (vo - vi)) / sqNorm (vo - vi) := rfl
  rw [dot_advance]
  have h1 := unboundedNominalTau_mul so vo si vi hv (tauCurrentMinUnbounded p so vo si vi)
  have h2 : tauCurrentMinUnbounded p so vo si vi * sqNorm (vo - vi) =
      2 * Real.sqrt (-horizontalDelta p (so - si) (vo - vi)) := by
    rw [hr]; field_simp
  nlinarith

/-- Port of PVS `tcas_tau.tau_current_decreasing`. -/
theorem tau_current_decreasing (p : HorizontalThresholds) (so vo si vi : Vec2) (t1 t2 : ℝ)
    (hvi : vi ≠ vo) :
    let s := so - si
    let v := vo - vi
    horizontalDelta p s v < 0 →
    let rr := tauCurrentMinUnbounded p so vo si vi
    let tr := unboundedNominalTau so vo si vi rr
    dot (s + t1 • v) v < 0 ∧ dot (s + t2 • v) v < 0 ∧ t1 < t2 ∧ t2 ≤ tr →
      tauCurrent p (so + t1 • vo) vo (si + t1 • vi) vi >
        tauCurrent p (so + t2 • vo) vo (si + t2 • vi) vi := by
  intro s v hD rr tr ⟨h1, h2, ht, htr⟩
  have hv : v ≠ 0 := sub_ne_zero.mpr hvi.symm
  have ha := sqNorm_pos hv
  rw [tauCurrent_shift, tauCurrent_shift]
  have hw := tau_min_point_dot p so vo si vi hvi
  set σ := Real.sqrt (-horizontalDelta p s v) with hσ
  have hσ2 : σ ^ 2 = -horizontalDelta p s v := Real.sq_sqrt (by linarith)
  have hσpos : 0 < σ := Real.sqrt_pos.mpr (by linarith)
  have hw2 : dot (s + t2 • v) v ≤ -σ := by
    have := dot_advance s v t2
    have h' := dot_advance s v tr
    change dot (s + tr • v) v = -σ at hw
    nlinarith
  have hdiff := tau_cmp_aux p s v t1 t2 ht h1 h2
  have hpos : 0 < dot (s + t1 • v) v * dot (s + t2 • v) v := mul_pos_of_neg_of_neg h1 h2
  have hw1 : dot (s + t1 • v) v < dot (s + t2 • v) v := by
    rw [dot_advance, dot_advance]; nlinarith
  have : 0 < tauModDef p (s + t1 • v) v - tauModDef p (s + t2 • v) v := by
    rw [hdiff]
    apply div_pos _ hpos
    apply mul_pos (by linarith)
    nlinarith
  linarith

/-- Port of PVS `tcas_tau.tau_current_increasing`. -/
theorem tau_current_increasing (p : HorizontalThresholds) (so vo si vi : Vec2) (t1 t2 : ℝ)
    (hvi : vi ≠ vo) :
    let s := so - si
    let v := vo - vi
    horizontalDelta p s v < 0 →
    let rr := tauCurrentMinUnbounded p so vo si vi
    let tr := unboundedNominalTau so vo si vi rr
    dot (s + t1 • v) v < 0 ∧ dot (s + t2 • v) v < 0 ∧ t1 < t2 ∧ t1 ≥ tr →
      tauCurrent p (so + t1 • vo) vo (si + t1 • vi) vi <
        tauCurrent p (so + t2 • vo) vo (si + t2 • vi) vi := by
  intro s v hD rr tr ⟨h1, h2, ht, htr⟩
  have hv : v ≠ 0 := sub_ne_zero.mpr hvi.symm
  have ha := sqNorm_pos hv
  rw [tauCurrent_shift, tauCurrent_shift]
  have hw := tau_min_point_dot p so vo si vi hvi
  set σ := Real.sqrt (-horizontalDelta p s v) with hσ
  have hσ2 : σ ^ 2 = -horizontalDelta p s v := Real.sq_sqrt (by linarith)
  have hσpos : 0 < σ := Real.sqrt_pos.mpr (by linarith)
  have hw1 : -σ ≤ dot (s + t1 • v) v := by
    have := dot_advance s v t1
    have h' := dot_advance s v tr
    change dot (s + tr • v) v = -σ at hw
    nlinarith
  have hdiff := tau_cmp_aux p s v t1 t2 ht h1 h2
  have hpos : 0 < dot (s + t1 • v) v * dot (s + t2 • v) v := mul_pos_of_neg_of_neg h1 h2
  have hw12 : dot (s + t1 • v) v < dot (s + t2 • v) v := by
    rw [dot_advance, dot_advance]; nlinarith
  have : tauModDef p (s + t1 • v) v - tauModDef p (s + t2 • v) v < 0 := by
    rw [hdiff]
    apply div_neg_of_neg_of_pos _ hpos
    apply mul_neg_of_pos_of_neg (by linarith)
    nlinarith
  linarith

end Daidalus

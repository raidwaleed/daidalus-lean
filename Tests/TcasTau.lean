module

import Daidalus
import Mathlib.Tactic.NormNum.RealSqrt

/-!
Kernel-checked concrete encounters for the TCAS II tau lemmas (`TcasTau`, `TcasRA2D`).

Geometry: ownship at `(100, y)` moving `(-10, 0)` toward a stationary intruder at the origin,
`DMOD = 20`. For `y = 25` the cross-track miss distance exceeds `DMOD`, so `Delta = -22500 < 0`
and `tau_current` has the unbounded minimum `2*sqrt(22500)/100 = 3`, attained at `t = 17/2`
where the state is `(15, 25)` (`|s|^2 = 850`, `s.v = -150`).
-/

open Daidalus

private noncomputable def p3 : HorizontalThresholds := ⟨3, 20, by norm_num, by norm_num⟩
private noncomputable def p2 : HorizontalThresholds := ⟨2, 20, by norm_num, by norm_num⟩

macro "tcas_numbers" : tactic => `(tactic|
  norm_num [timeOfMinTau, nominalTau, unboundedNominalTau, tauCurrentMinUnbounded,
    tauCurrent, tauModDef, horizontalDelta, det, sqNorm, dot, dotAt, raTauAt, minTauUndef,
    p3, p2, smul_eq_mul])

-- Delta < 0 and the unbounded minimum of tau_current is exactly 3.
example : horizontalDelta p3 ((100, 25) - 0) ((-10, 0) - 0) = -22500 := by
  tcas_numbers

example : tauCurrentMinUnbounded p3 (100, 25) (-10, 0) 0 0 = 3 := by
  tcas_numbers

-- The time of minimum tau (`Delta < 0` branch) is `c0 - r/2 = 10 - 3/2`.
example : timeOfMinTau p3 0 20 (100, 25) (-10, 0) 0 0 = 17 / 2 := by
  tcas_numbers

-- `tau_current_min_unbounded_attained`: tau_current at that time equals the minimum.
example : tauCurrent p3 ((100, 25) + (17 / 2 : ℝ) • (-10, 0)) (-10, 0)
    ((0 : Vec2) + (17 / 2 : ℝ) • 0) 0 = 3 := by
  tcas_numbers

-- The same time is the minimum of the `RA2D` lookahead: TAU = 3 gives a resolution advisory ...
example : horizontalRaExists p3 0 20 (100, 25) (-10, 0) 0 0 := by
  refine (RA2D_def p3 0 20 le_rfl (by norm_num) _ _ _ _).mpr (Or.inr ?_)
  have hm : timeOfMinTau p3 0 20 (100, 25) (-10, 0) 0 0 = 17 / 2 := by tcas_numbers
  rw [hm]
  exact horizontalRAAt_of_raTauAt p3 _ _ _ _ _ (by norm_num) (by tcas_numbers)

-- ... and TAU = 2 does not (the minimum tau, 3, exceeds TAU), checked through `RA2D_def`.
example : ¬ horizontalRaExists p2 0 20 (100, 25) (-10, 0) 0 0 := by
  rw [RA2D_def p2 0 20 le_rfl (by norm_num)]
  rintro (⟨hD, _, _⟩ | h)
  · revert hD; tcas_numbers
  · have hm : timeOfMinTau p2 0 20 (100, 25) (-10, 0) 0 0 = 17 / 2 := by tcas_numbers
    rw [hm, horizontalRAAt_iff _ _ _ _ _ _ (by norm_num)] at h
    revert h; tcas_numbers

-- Head-on (`Delta >= 0`): minimum range at c0 = 10; `min_tau_undef` holds, so RA2D holds.
example : RA2D p3 0 20 (100, 0) (-10, 0) 0 0 := by
  left; tcas_numbers

example : timeOfMinTau p3 0 20 (100, 0) (-10, 0) 0 0 = 10 := by
  tcas_numbers

-- `nom_tau_dot_lt2` on a concrete state.
example : dot (((100, 25) - 0) + nominalTau 0 20 (100, 25) (-10, 0) 0 0 1 • ((-10, 0) - 0))
    ((-10, 0) - 0) < 0 :=
  nom_tau_dot_lt2 0 20 (100, 25) (-10, 0) 0 0 1 one_pos 5 ⟨by norm_num, by norm_num⟩
    ⟨by tcas_numbers, by tcas_numbers⟩

-- `dot_at_neg` is a derivative domain.
example : DerivDomain (dotAtNeg (100, 25) (-10, 0) 0 0) := dot_at_neg_deriv_domain _ _ _ _

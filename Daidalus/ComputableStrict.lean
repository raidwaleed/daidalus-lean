module

public import Daidalus.ComputableCore

@[expose] public section

/-!
# Zero-dependency computable strict (positive-duration) threshold alertor

Pure Lean 4 (`Init` only, via `Daidalus.ComputableCore`; no Mathlib) exact-rational decision
procedure for the strict alerting predicate `threshAlertStrict` of `Daidalus.AlertingStrict`:
the `WCV_taumod_interval` over `[0, alertingTime]` has strictly positive duration, as required
by PVS `alertor_from_conf` (`ent_ex`2 - ent_ex`1 > 0`).

The vertical interval `[e₁, e₂]` is rational. The horizontal `taumod` warning set is the
interval `[r₋, θ₊]` (intersected with the vertical interval) whose endpoints are roots of
quadratics; "contains two distinct points" is decided without any square-root approximation by
the sign conditions below, using that for `0 ≤ Δ`
`x < √Δ ↔ x < 0 ∨ x² < Δ`, with `x = a e₁ + s·v` for `e₁ < θ₊`, and
`x = -(2 a e₂ + b)` (so `x² - d = -4a (a e₂² + b e₂ + c)`) for `r₋ < e₂`.

Exact bidirectional refinement against the real-valued `threshAlertStrict` and
`alertLevelStrict` is proved in `Daidalus.ComputableStrictSpec`.
-/

namespace Daidalus

/-- Exact sqrt-free test: do two distinct times `t₁ < t₂` in `[e₁, e₂]` exist at which the
horizontal `taumod` warning holds for `s + t v`?

* `v = 0`: the warning is constant, so this is `e₁ < e₂ ∧ |s|² ≤ D²`.
* `v ≠ 0` (`a = |v|² > 0`, `Δ = D² a - det²`): the warning set is `{t | 0 ≤ Δ ∧ r₋ ≤ t ≤ θ₊}`,
  so the answer is `e₁ < e₂ ∧ 0 ≤ Δ ∧ e₁ < θ₊ ∧ r₋ < e₂ ∧ r₋ < θ₊`, with
  `e₁ < θ₊ ↔ x < 0 ∨ x² < Δ`, `r₋ < e₂ ↔ 0 < 2 a e₂ + b ∨ a e₂² + b e₂ + c < 0` and
  `r₋ < θ₊ ↔ 0 < TTHR ∨ 0 < Δ`. -/
def horizontalTaumodStrictQ (p : HorizontalThresholdsQ) (e1 e2 : Rat) (s v : Vec2Q) : Bool :=
  if sqNormQ v = 0 then
    decide (e1 < e2 ∧ sqNormQ s ≤ p.distance * p.distance)
  else
    let a := sqNormQ v
    let d := dotQ s v
    let b := 2 * d + p.time * a
    let c := sqNormQ s + p.time * d - p.distance * p.distance
    let x := a * e1 + d
    let dl := horizontalDeltaQ p s v
    decide (e1 < e2 ∧ 0 ≤ dl ∧ (x < 0 ∨ x * x < dl) ∧
      (0 < 2 * a * e2 + b ∨ a * e2 * e2 + b * e2 + c < 0) ∧ (0 < p.time ∨ 0 < dl))

/-- Computable 3D strict `WCVTaumod` detector over `[B, T]`: the warning holds at two distinct
times of the window. Intersects the rational vertical interval with the horizontal strict test. -/
def wcvTaumodStrictQ (p : WellClearThresholdsQ) (B T : Rat) (s v : Vec3Q) : Bool :=
  if B < T then
    let ve := verticalIntervalQ p.vertical B T s.2 v.2
    horizontalTaumodStrictQ p.horizontal ve.1 ve.2 s.1 v.1
  else false

/-- Computable strict threshold alertor over `Rat` (positive-duration conflict interval). -/
def threshAlertStrictQ (cfg : AlertLevelConfigQ) (s v : Vec3Q) : Bool :=
  wcvTaumodStrictQ cfg.thresholds 0 cfg.alertingTime s v

def alertLevelStrictRevQ : List AlertLevelConfigQ → Vec3Q → Vec3Q → Nat
  | [], _, _ => 0
  | cfg :: rest, s, v =>
      if threshAlertStrictQ cfg s v then rest.length + 1 else alertLevelStrictRevQ rest s v

def alertLevelStrictQ (levels : List AlertLevelConfigQ) (s v : Vec3Q) : Nat :=
  alertLevelStrictRevQ levels.reverse s v

end Daidalus

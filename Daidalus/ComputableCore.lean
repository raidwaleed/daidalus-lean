module

@[expose] public section

/-!
# Zero-dependency computable exact-rational (`Rat`) `WCVTaumod` core

Pure Lean 4 (`Init` only — zero Mathlib dependencies) executable exact-rational
implementation of the three-dimensional `taumod` well-clear detector (RTCA DO-365 /
FAA DAA) and multi-level threshold alertor. Eliminates `Real.sqrt` without
approximation via exact degree-2 rational polynomial inequalities.

Exact bidirectional refinement against the noncomputable real-valued NASA DAIDALUS
specification (`WCVTaumodDetection` and `alertLevel`) is proved in
`Daidalus.ComputableTaumod`.
-/

namespace Daidalus

abbrev Vec2Q := Rat × Rat
abbrev Vec3Q := Vec2Q × Rat

structure HorizontalThresholdsQ where
  time : Rat
  distance : Rat
  time_nonneg : 0 ≤ time
  distance_pos : 0 < distance

structure VerticalThresholdsQ where
  time : Rat
  altitude : Rat
  time_nonneg : 0 ≤ time
  altitude_pos : 0 < altitude

structure WellClearThresholdsQ where
  horizontal : HorizontalThresholdsQ
  vertical : VerticalThresholdsQ

structure AlertLevelConfigQ where
  thresholds : WellClearThresholdsQ
  alertingTime : Rat
  alertingTime_pos : 0 < alertingTime

def absQ (x : Rat) : Rat := if x < 0 then -x else x

def dotQ (s v : Vec2Q) : Rat := s.1 * v.1 + s.2 * v.2

def sqNormQ (s : Vec2Q) : Rat := dotQ s s

def detQ (s v : Vec2Q) : Rat := s.1 * v.2 - s.2 * v.1

def advance2Q (s v : Vec2Q) (t : Rat) : Vec2Q := (s.1 + t * v.1, s.2 + t * v.2)

def horizontalDeltaQ (p : HorizontalThresholdsQ) (s v : Vec2Q) : Rat :=
  p.distance * p.distance * sqNormQ v - detQ s v * detQ s v

def horizontalTCAQ (s v : Vec2Q) : Rat := -(dotQ s v) / sqNormQ v

def tauModDefQ (p : HorizontalThresholdsQ) (s v : Vec2Q) : Rat :=
  (p.distance * p.distance - sqNormQ s) / dotQ s v

def timeToCoaltitudeQ (sz vz : Rat) : Rat :=
  if sz * vz < 0 then -(sz / vz) else -1

def verticalWCVBoolQ (p : VerticalThresholdsQ) (sz vz : Rat) : Bool :=
  decide (absQ sz ≤ p.altitude ∨
    (0 ≤ timeToCoaltitudeQ sz vz ∧ timeToCoaltitudeQ sz vz ≤ p.time))

def thetaHQ (height sz vz eps : Rat) : Rat :=
  (eps * (if vz < 0 then -1 else 1) * height - sz) / vz

def coaltEntryExitQ (p : VerticalThresholdsQ) (sz vz : Rat) : Rat × Rat :=
  (thetaHQ (max p.altitude (absQ vz * p.time)) sz vz (-1),
   thetaHQ p.altitude sz vz 1)

def verticalIntervalQ (p : VerticalThresholdsQ) (B T sz vz : Rat) : Rat × Rat :=
  if vz = 0 then
    if absQ sz ≤ p.altitude then (B, T) else (T, B)
  else
    let ce := coaltEntryExitQ p sz vz
    if T < ce.1 ∨ ce.2 < B then (T, B)
    else (max B ce.1, min T ce.2)

/-- Computable pointwise horizontal `taumod` test over `Rat`. -/
def horizontalWCVTaumodBoolQ (p : HorizontalThresholdsQ) (s v : Vec2Q) : Bool :=
  if sqNormQ s ≤ p.distance * p.distance then true
  else
    let sv := dotQ s v
    if sv < 0 then
      let tca := horizontalTCAQ s v
      let miss := sqNormQ (advance2Q s v tca)
      decide (miss ≤ p.distance * p.distance ∧ tauModDefQ p s v ≤ p.time)
    else false

/-- Computable sqrt-free horizontal `taumod` lookahead detector over `[0, H]` (`H > 0`).
Eliminates `Real.sqrt` using `quadRoot a b c (-1) ≤ H ↔ 0 ≤ 2*a*H + b ∨ a*H^2 + b*H + c ≤ 0`. -/
def horizontalTaumodDetectQ (p : HorizontalThresholdsQ) (H : Rat) (s v : Vec2Q) : Bool :=
  if sqNormQ s ≤ p.distance * p.distance then true
  else if sqNormQ v = 0 then false
  else if 0 ≤ dotQ s v then false
  else if horizontalDeltaQ p s v < 0 then false
  else
    let a := sqNormQ v
    let b := 2 * dotQ s v + p.time * a
    let c := sqNormQ s + p.time * dotQ s v - p.distance * p.distance
    decide (0 ≤ 2 * a * H + b ∨ a * H * H + b * H + c ≤ 0)

/-- Computable 3D `WCVTaumod` lookahead detector over `[B, T]` (`0 ≤ B`, `0 < T`). -/
def wcvTaumodDetectQ (p : WellClearThresholdsQ) (B T : Rat) (s v : Vec3Q) : Bool :=
  if B = T then
    horizontalWCVTaumodBoolQ p.horizontal (advance2Q s.1 v.1 B) v.1 &&
      verticalWCVBoolQ p.vertical (s.2 + B * v.2) v.2
  else if T < B then false
  else
    let ve := verticalIntervalQ p.vertical B T s.2 v.2
    if ve.2 < ve.1 then false
    else if ve.1 = ve.2 then
      horizontalWCVTaumodBoolQ p.horizontal (advance2Q s.1 v.1 ve.1) v.1
    else
      horizontalTaumodDetectQ p.horizontal (ve.2 - ve.1) (advance2Q s.1 v.1 ve.1) v.1

/-- Computable multi-level threshold alertor over `Rat`. -/
def threshAlertQ (cfg : AlertLevelConfigQ) (s v : Vec3Q) : Bool :=
  wcvTaumodDetectQ cfg.thresholds 0 cfg.alertingTime s v

def alertLevelRevQ : List AlertLevelConfigQ → Vec3Q → Vec3Q → Nat
  | [], _, _ => 0
  | cfg :: rest, s, v =>
      if threshAlertQ cfg s v then rest.length + 1 else alertLevelRevQ rest s v

def alertLevelQ (levels : List AlertLevelConfigQ) (s v : Vec3Q) : Nat :=
  alertLevelRevQ levels.reverse s v

end Daidalus

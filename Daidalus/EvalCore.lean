module

public import Daidalus.ComputableCore

@[expose] public section

/-!
# Pure decision logic of the `daidalus_eval` executable (zero Mathlib dependency)

The executable `Tools.DaidalusEval` only does I/O; everything between "a line of text" and
"a Boolean" lives here so that it can be reasoned about in `Daidalus.EvalSpec`:

* `parseRat` turns a numerator/denominator token pair into a `Rat`;
* `parseLine` splits a line into 24 tokens and parses them into an `EvalInput`;
* `evalRats` checks the domain conditions of the refinement theorem and calls
  `wcvTaumodDetectQ`;
* `evalLine` is `parseLine` followed by `evalRats`.

This file imports only `Daidalus.ComputableCore` (`Init` only).
-/

namespace Daidalus

/-- The twelve rational inputs of `daidalus_eval`, in command-line order. -/
structure EvalInput where
  tthr : Rat
  dthr : Rat
  tcoa : Rat
  zthr : Rat
  B : Rat
  T : Rat
  sx : Rat
  sy : Rat
  sz : Rat
  vx : Rat
  vy : Rat
  vz : Rat

def EvalInput.pos (x : EvalInput) : Vec3Q := ((x.sx, x.sy), x.sz)
def EvalInput.vel (x : EvalInput) : Vec3Q := ((x.vx, x.vy), x.vz)

def parseRat (numStr denStr : String) : Except String Rat := do
  let some num := numStr.toInt?
    | throw s!"invalid integer numerator: {numStr}"
  let some den := denStr.toNat?
    | throw s!"invalid natural denominator: {denStr}"
  if den = 0 then
    throw "zero denominator"
  pure (mkRat num den)

/-- Domain and decision logic. `wcvTaumodDetectQ_iff` is proved only for `0 ≤ B` and `0 < T`;
every other window is rejected so that each answer is covered by the refinement theorem. -/
def evalRats (x : EvalInput) : Except String Bool :=
  if 0 ≤ x.B then
    if 0 < x.T then
      if htthr : 0 ≤ x.tthr then
        if hdthr : 0 < x.dthr then
          if htcoa : 0 ≤ x.tcoa then
            if hzthr : 0 < x.zthr then
              let p : WellClearThresholdsQ :=
                ⟨⟨x.tthr, x.dthr, htthr, hdthr⟩, ⟨x.tcoa, x.zthr, htcoa, hzthr⟩⟩
              .ok (wcvTaumodDetectQ p x.B x.T x.pos x.vel)
            else .error "ZTHR must be positive"
          else .error "TCOA must be nonnegative"
        else .error "DTHR must be positive"
      else .error "TTHR must be nonnegative"
    else .error "T must be positive"
  else .error "B must be nonnegative"

/-- Split a line into 24 integer tokens and parse them into 12 rationals. -/
def parseLine (line : String) : Except String EvalInput := do
  let parts := line.splitOn " " |>.filter (· ≠ "") |>.toArray
  if h : parts.size ≠ 24 then
    throw s!"expected 24 integer tokens (12 num/den pairs), got {parts.size}"
  else
    have hs : parts.size = 24 := Decidable.of_not_not h
    let tthr ← parseRat (parts[0]'(by omega)) (parts[1]'(by omega))
    let dthr ← parseRat (parts[2]'(by omega)) (parts[3]'(by omega))
    let tcoa ← parseRat (parts[4]'(by omega)) (parts[5]'(by omega))
    let zthr ← parseRat (parts[6]'(by omega)) (parts[7]'(by omega))
    let B    ← parseRat (parts[8]'(by omega)) (parts[9]'(by omega))
    let T    ← parseRat (parts[10]'(by omega)) (parts[11]'(by omega))
    let sx   ← parseRat (parts[12]'(by omega)) (parts[13]'(by omega))
    let sy   ← parseRat (parts[14]'(by omega)) (parts[15]'(by omega))
    let sz   ← parseRat (parts[16]'(by omega)) (parts[17]'(by omega))
    let vx   ← parseRat (parts[18]'(by omega)) (parts[19]'(by omega))
    let vy   ← parseRat (parts[20]'(by omega)) (parts[21]'(by omega))
    let vz   ← parseRat (parts[22]'(by omega)) (parts[23]'(by omega))
    pure ⟨tthr, dthr, tcoa, zthr, B, T, sx, sy, sz, vx, vy, vz⟩

def evalLine (line : String) : Except String Bool := do
  evalRats (← parseLine line)

end Daidalus

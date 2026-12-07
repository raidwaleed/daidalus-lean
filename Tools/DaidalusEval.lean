module

import Daidalus.ComputableCore

open Daidalus

private def parseRat (numStr denStr : String) : Except String Rat := do
  let some num := numStr.toInt?
    | throw s!"invalid integer numerator: {numStr}"
  let some den := denStr.toNat?
    | throw s!"invalid natural denominator: {denStr}"
  if den = 0 then
    throw "zero denominator"
  pure (mkRat num den)

private def evalLine (line : String) : Except String Bool := do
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
    -- `wcvTaumodDetectQ_iff` is proved only for `0 ≤ B` and `0 < T`; reject every
    -- other window so that each printed answer is covered by the refinement theorem.
    unless 0 ≤ B do throw "B must be nonnegative"
    unless 0 < T do throw "T must be positive"
    if htthr : 0 ≤ tthr then
      if hdthr : 0 < dthr then
        if htcoa : 0 ≤ tcoa then
          if hzthr : 0 < zthr then
            let p : WellClearThresholdsQ :=
              ⟨⟨tthr, dthr, htthr, hdthr⟩, ⟨tcoa, zthr, htcoa, hzthr⟩⟩
            pure (wcvTaumodDetectQ p B T ((sx, sy), sz) ((vx, vy), vz))
          else throw "ZTHR must be positive"
        else throw "TCOA must be nonnegative"
      else throw "DTHR must be positive"
    else throw "TTHR must be nonnegative"

public def main : IO UInt32 := do
  let stdin ← IO.getStdin
  let content ← stdin.readToEnd
  let lines := content.splitOn "\n" |>.map String.trimAscii |>.map (·.toString) |>.filter (· ≠ "")
  let mut failed : Bool := false
  for line in lines do
    match evalLine line with
    | .ok b => IO.println (if b then "1" else "0")
    | .error err =>
        IO.eprintln s!"ERROR: {err}"
        failed := true
  pure (if failed then 1 else 0)

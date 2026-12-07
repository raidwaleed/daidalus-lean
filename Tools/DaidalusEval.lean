module

import Daidalus.EvalCore

open Daidalus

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

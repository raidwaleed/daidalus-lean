module

import Daidalus

/-!
Regression tests for the executable's pure decision logic `Daidalus.evalRats`
(`Daidalus.EvalCore`).
-/

open Daidalus

private def evalOk : EvalInput :=
  ⟨35, 4000, 0, 450, 0, 60, 0, 0, 0, 0, 0, 0⟩

private def result : Except String Bool → String
  | .ok true => "1"
  | .ok false => "0"
  | .error e => "ERROR: " ++ e

-- valid input: co-located, stationary intruder is in violation
example : result (evalRats evalOk) = "1" := by decide +kernel
-- B < 0 is rejected
example : result (evalRats { evalOk with B := -1 }) = "ERROR: B must be nonnegative" := by
  decide +kernel
-- T = 0 is rejected
example : result (evalRats { evalOk with T := 0 }) = "ERROR: T must be positive" := by
  decide +kernel
-- far away stationary intruder: no violation
example : result (evalRats { evalOk with sx := 100000 }) = "0" := by decide +kernel

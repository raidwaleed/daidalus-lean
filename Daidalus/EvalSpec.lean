module

public import Daidalus.EvalCore
public import Daidalus.ComputableTaumod

@[expose] public section

/-!
# End-to-end correctness of the `daidalus_eval` dispatch

Connects the value computed by `Daidalus.evalRats` / `Daidalus.evalLine` (the pure logic of the
`daidalus_eval` executable, `Daidalus.EvalCore`) to the real-valued specification through
`Daidalus.wcvTaumodDetectQ_iff_exists`.

**Proved:** if the executable's decision function returns `.ok b`, then all six domain
conditions hold and `b = true` iff some real `t ∈ [B, T]` violates `WCVTaumod`; on valid input it
never errors; and for an arbitrary input line, `.ok b` implies that there are twelve rationals
(the parsed values) satisfying the above.

**Not proved:** that `String.toInt?`, `String.toNat?` and `String.splitOn` turn the decimal
text the user typed into the integers the user meant. `evalLine_ok_spec` is deliberately
existential over the parsed values; it says nothing about which values were parsed.
-/

namespace Daidalus

/-- The six domain conditions checked by `evalRats`. -/
def EvalInput.Valid (x : EvalInput) : Prop :=
  0 ≤ x.B ∧ 0 < x.T ∧ 0 ≤ x.tthr ∧ 0 < x.dthr ∧ 0 ≤ x.tcoa ∧ 0 < x.zthr

/-- The well-clear thresholds built from a valid input. -/
def EvalInput.thresholds (x : EvalInput) (h : x.Valid) : WellClearThresholdsQ :=
  ⟨⟨x.tthr, x.dthr, h.2.2.1, h.2.2.2.1⟩, ⟨x.tcoa, x.zthr, h.2.2.2.2.1, h.2.2.2.2.2⟩⟩

/-- Specification of a Boolean answer `b` for a valid input. -/
def EvalInput.Spec (x : EvalInput) (h : x.Valid) (b : Bool) : Prop :=
  b = true ↔ ∃ t : ℝ, ((x.B : ℝ) ≤ t ∧ t ≤ (x.T : ℝ)) ∧
    WCVTaumod (x.thresholds h).toReal (x.pos.toReal + t • x.vel.toReal) x.vel.toReal

theorem evalRats_valid_eq (x : EvalInput) (h : x.Valid) :
    evalRats x = .ok (wcvTaumodDetectQ (x.thresholds h) x.B x.T x.pos x.vel) := by
  obtain ⟨hB, hT, h1, h2, h3, h4⟩ := h
  simp [evalRats, EvalInput.thresholds, hB, hT, h1, h2, h3, h4]

/-- On valid input `evalRats` never errors. -/
theorem evalRats_ok_of_valid (x : EvalInput) (h : x.Valid) :
    evalRats x = .ok (wcvTaumodDetectQ (x.thresholds h) x.B x.T x.pos x.vel) :=
  evalRats_valid_eq x h

theorem evalRats_ok_valid (x : EvalInput) (b : Bool) (h : evalRats x = .ok b) : x.Valid := by
  unfold evalRats at h
  by_cases hB : 0 ≤ x.B <;> by_cases hT : 0 < x.T <;> by_cases h1 : 0 ≤ x.tthr <;>
    by_cases h2 : 0 < x.dthr <;> by_cases h3 : 0 ≤ x.tcoa <;> by_cases h4 : 0 < x.zthr <;>
    simp_all [EvalInput.Valid]

/-- Dispatch correctness: if `evalRats x = .ok b`, the domain conditions hold and `b` is the
answer of the real-valued `WCVTaumod` specification over the lookahead window `[B, T]`. -/
theorem evalRats_ok_spec (x : EvalInput) (b : Bool) (h : evalRats x = .ok b) :
    ∃ hv : x.Valid, b = true ↔ ∃ t : ℝ, ((x.B : ℝ) ≤ t ∧ t ≤ (x.T : ℝ)) ∧
      WCVTaumod (x.thresholds hv).toReal (x.pos.toReal + t • x.vel.toReal) x.vel.toReal := by
  obtain hv := evalRats_ok_valid x b h
  refine ⟨hv, ?_⟩
  rw [evalRats_valid_eq x hv] at h
  cases h
  exact wcvTaumodDetectQ_iff_exists _ _ _ hv.1 hv.2.1 _ _

/-- Converse: valid input never errors, and the result is the refinement-theorem answer. -/
theorem evalRats_total (x : EvalInput) (hv : x.Valid) :
    ∃ b, evalRats x = .ok b ∧ (b = true ↔ ∃ t : ℝ, ((x.B : ℝ) ≤ t ∧ t ≤ (x.T : ℝ)) ∧
      WCVTaumod (x.thresholds hv).toReal (x.pos.toReal + t • x.vel.toReal) x.vel.toReal) :=
  ⟨_, evalRats_valid_eq x hv, wcvTaumodDetectQ_iff_exists _ _ _ hv.1 hv.2.1 _ _⟩

/-- Top-level statement for the executable's per-line function: whenever `evalLine line` answers
`b`, there are twelve rationals (the parsed values) satisfying the domain conditions for which
`b` is the answer of the real-valued specification. Existential over the parsed values: the
string-to-integer step is not verified. -/
theorem evalLine_ok_spec (line : String) (b : Bool) (h : evalLine line = .ok b) :
    ∃ (x : EvalInput) (hv : x.Valid), b = true ↔ ∃ t : ℝ, ((x.B : ℝ) ≤ t ∧ t ≤ (x.T : ℝ)) ∧
      WCVTaumod (x.thresholds hv).toReal (x.pos.toReal + t • x.vel.toReal) x.vel.toReal := by
  unfold evalLine at h
  cases hp : parseLine line with
  | error e => simp [hp, bind, Except.bind] at h
  | ok x =>
    simp [hp, bind, Except.bind] at h
    obtain ⟨hv, hs⟩ := evalRats_ok_spec x b h
    exact ⟨x, hv, hs⟩

end Daidalus

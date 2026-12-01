module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Bounded entry/exit intervals

Translation of the bounded interval representation and two named lemmas in NASA DAIDALUS
`PVS/WellClear/EntryExit_interval.pvs`. See `NOTICE.md` for attribution.
-/

namespace Daidalus

/-- The PVS lookahead parameters: `B : nnreal` and `T > B`. -/
structure Lookahead where
  start : ℝ
  finish : ℝ
  start_nonneg : 0 ≤ start
  valid : start < finish

/-- Endpoints are in the lookahead window; reversed endpoints encode emptiness. -/
structure EntryExit (w : Lookahead) where
  entry : ℝ
  exit : ℝ
  entry_bounds : w.start ≤ entry ∧ entry ≤ w.finish
  exit_bounds : w.start ≤ exit ∧ exit ≤ w.finish

namespace EntryExit

def empty (w : Lookahead) : EntryExit w :=
  ⟨w.finish, w.start, ⟨w.valid.le, le_rfl⟩, ⟨le_rfl, w.valid.le⟩⟩

def whole (w : Lookahead) : EntryExit w :=
  ⟨w.start, w.finish, ⟨le_rfl, w.valid.le⟩, ⟨w.valid.le, le_rfl⟩⟩

def Nonempty {w : Lookahead} (ee : EntryExit w) : Prop := ee.entry ≤ ee.exit

def Singleton {w : Lookahead} (ee : EntryExit w) : Prop := ee.entry = ee.exit

def Mem {w : Lookahead} (r : ℝ) (ee : EntryExit w) : Prop :=
  ee.entry ≤ r ∧ r ≤ ee.exit

def Subinterval {w : Lookahead} (inner outer : EntryExit w) : Prop :=
  outer.entry ≤ inner.entry ∧ inner.exit ≤ outer.exit

/-- Port of PVS `nonempty_def`; the witness is constrained to the lookahead. -/
theorem nonempty_def {w : Lookahead} (ee : EntryExit w) :
    ee.Nonempty ↔ ∃ r : ℝ, w.start ≤ r ∧ r ≤ w.finish ∧ ee.Mem r := by
  constructor
  · intro h
    exact ⟨ee.entry, ee.entry_bounds.1, ee.entry_bounds.2, le_rfl, h⟩
  · rintro ⟨r, _, _, h₁, h₂⟩
    exact le_trans h₁ h₂

/-- Port of PVS `nonempty_subint`. -/
theorem nonempty_subint {w : Lookahead} (inner outer : EntryExit w)
    (hn : inner.Nonempty) (hs : inner.Subinterval outer) : outer.Nonempty :=
  le_trans hs.1 (le_trans hn hs.2)

theorem not_mem_empty (w : Lookahead) (r : ℝ) : ¬ (empty w).Mem r := by
  intro h
  have hw := w.valid
  change w.finish ≤ r ∧ r ≤ w.start at h
  linarith [h.1, h.2]

end EntryExit

end Daidalus

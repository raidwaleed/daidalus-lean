module

public import Daidalus.WellClearTaumod
public import Daidalus.WellClearTep
public import Daidalus.WellClearTau

@[expose] public section

/-!
# Full four-detector WellClear inclusion lattice

Independent translation of all six named results in NASA DAIDALUS
`PVS/WellClear/WCV_inclusion.pvs`, establishing the complete ordering of time variables
`tep ≤ taumod ≤ tcpa ≤ safe_tau` (on `preLe` states) and the reversed three-dimensional
well-clear volume inclusion chain:
`WCV_tau ⊆ WCV_tcpa ⊆ WCV_taumod ⊆ WCV_tep`.
(`taumod_le_tcpa` is proved in `Daidalus.HorizontalTaumod` and re-exported here.)
See `SOURCE_MAP.md` and `NOTICE.md`.
-/

namespace Daidalus

/-- Port of PVS `WCV_inclusion.tcpa_le_tau`. -/
theorem tcpa_le_tau (p : HorizontalThresholds) :
    timeVariableLE p tcpaTimeVariable safeTauTimeVariable := by
  intro s v hp
  change tcpa s v ≤ safeTau s v
  simp only [tcpa_eq_horizontalTCA, safeTau, hp.1, ↓reduceIte]
  exact tau_tca s v hp.1

/-- Port of PVS `WCV_inclusion.tep_le_taumod`. -/
theorem tep_le_taumod (p : HorizontalThresholds) :
    timeVariableLE p (tepTimeVariable p) (taumodTimeVariable p) := by
  intro s v hp
  have hv : v ≠ 0 := velocity_ne_zero_of_dot_ne_zero (ne_of_lt hp.1)
  have hd := pre_Delta_ge_0 p s v hp
  change tep p s v ≤ taumod p s v
  simp only [tep, taumod, hp.1, hd, and_self, ↓reduceIte]
  rw [← tau_mod_eq p s v (ne_of_lt hp.1)]
  exact tau_mod_Theta_D p s v hd hp.1 hp.2.1.le hv

/-- Port of PVS `WCV_inclusion.WCV_taumod_inclusion`: `WCV_taumod ⊆ WCV_tep`. -/
theorem WCV_taumod_inclusion (p : WellClearThresholds) :
    WCVInclusion p (taumodTimeVariable p.horizontal) (tepTimeVariable p.horizontal) :=
  WCV_inclusion p (taumodTimeVariable p.horizontal) (tepTimeVariable p.horizontal)
    (taumod_pre_timevar p.horizontal) (tep_pre_timevar p.horizontal)
    (tep_le_taumod p.horizontal)

/-- Port of PVS `WCV_inclusion.WCV_tcpa_inclusion`:
`WCV_tcpa ⊆ WCV_taumod` and `WCV_tcpa ⊆ WCV_tep`. -/
theorem WCV_tcpa_inclusion (p : WellClearThresholds) :
    WCVInclusion p tcpaTimeVariable (taumodTimeVariable p.horizontal) ∧
    WCVInclusion p tcpaTimeVariable (tepTimeVariable p.horizontal) :=
  ⟨WCV_tcpa_taumod_inclusion p,
   WCV_inclusion_trans p tcpaTimeVariable (taumodTimeVariable p.horizontal)
     (tepTimeVariable p.horizontal)
     (WCV_tcpa_taumod_inclusion p) (WCV_taumod_inclusion p)⟩

/-- Port of PVS `WCV_inclusion.WCV_tau_inclusion`:
`WCV_tau ⊆ WCV_tcpa`, `WCV_tau ⊆ WCV_taumod`, and `WCV_tau ⊆ WCV_tep`. -/
theorem WCV_tau_inclusion (p : WellClearThresholds) :
    WCVInclusion p safeTauTimeVariable tcpaTimeVariable ∧
    WCVInclusion p safeTauTimeVariable (taumodTimeVariable p.horizontal) ∧
    WCVInclusion p safeTauTimeVariable (tepTimeVariable p.horizontal) := by
  have h1 : WCVInclusion p safeTauTimeVariable tcpaTimeVariable :=
    WCV_inclusion p safeTauTimeVariable tcpaTimeVariable
      (safe_tau_pre_timevar p.horizontal) (tcpa_pre_timevar p.horizontal)
      (tcpa_le_tau p.horizontal)
  have htcpa := WCV_tcpa_inclusion p
  exact ⟨h1,
    WCV_inclusion_trans p safeTauTimeVariable tcpaTimeVariable
      (taumodTimeVariable p.horizontal) h1 htcpa.1,
    WCV_inclusion_trans p safeTauTimeVariable tcpaTimeVariable
      (tepTimeVariable p.horizontal) h1 htcpa.2⟩

end Daidalus

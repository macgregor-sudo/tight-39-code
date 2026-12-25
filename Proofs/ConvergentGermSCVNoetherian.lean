/-
First-party transfer of Noetherianity.
License: Apache-2.0, as declared for this package in formalization.yaml.
The sole Noetherian input is the
finite-coordinate theorem of Proofs/SeveralComplexVariables (SCV) imported below, including its
actual analytic Weierstrass proof closure. No unproved instance or comparison axiom.
-/
module

public import ConvergentGermSCVBridge
public import SeveralComplexVariables.AnalyticGerm.Noetherian

@[expose] public section

namespace ConvergentGermSCVBridge

open ConvergentResidualJets

/-- Noetherianity of the unchanged analytic-representative germ ring. -/
theorem germRing_isNoetherianRing (n : ℕ) : IsNoetherianRing (GermRing n) := by
  letI : IsNoetherianRing
      (SeveralComplexVariables.AnalyticGerm ℂ (0 : Fin n → ℂ)) :=
    SeveralComplexVariables.AnalyticGerm.isNoetherianRing_coordinates n
  exact isNoetherianRing_of_ringEquiv _ (germEquiv n).symm.toRingEquiv

end ConvergentGermSCVBridge

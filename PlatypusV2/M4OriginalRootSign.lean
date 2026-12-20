module

public import PlatypusV2.M4OriginalEndpointIdentity
public import PlatypusV2.M4NormalizedRootSign

@[expose] public section

namespace PlatypusV2.M4OriginalRootSign
open M4Cutoff

/-- Strict sign for the native cutoff payoff at exactly t=67/256, x=0.
Only the exact normalized-root theorem and the original definitional
identity are used; no interval evaluator or supplied inequality. -/
theorem actual_F67_negative (R : ℝ) (hR : 1 < R) (hroot : R^3 = R^2+1) :
    payoff (189/256) (Real.log R/(189/256)) 0 < 0 := by
  rw [M4OriginalEndpointIdentity.actual_endpoint_eq]
  exact M4NormalizedRootSign.endpoint_negative_at_plastic_root R hR hroot

#print axioms actual_F67_negative
end PlatypusV2.M4OriginalRootSign

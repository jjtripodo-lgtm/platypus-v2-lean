module

public import PlatypusV2.M4DirectBoundary
public import PlatypusV2.M4PlasticGroundStandalone

@[expose] public section

namespace PlatypusV2.M4NormalizedRootSign

theorem endpoint_negative_at_plastic_root (R : ℝ) (hR : 1 < R)
    (hroot : R ^ 3 = R ^ 2 + 1) :
    M4DirectBoundary.normalizedEndpoint (Real.log R) < 0 := by
  obtain ⟨hlo, hhi⟩ := M4PlasticGroundStandalone.plastic_ground R hR hroot
  exact M4DirectBoundary.boundary67_negative (Real.log R) hlo hhi

#print axioms endpoint_negative_at_plastic_root
end PlatypusV2.M4NormalizedRootSign

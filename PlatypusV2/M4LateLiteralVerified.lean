module

public import PlatypusV2.M4LateLiteralCertified
public import PlatypusV2.M4LateLiteralSound

@[expose] public section

namespace PlatypusV2.M4LateLiteralVerified

theorem checked_late_grid_and_zero (R : ℝ) (hR : 1 < R) (hroot : R^3=R^2+1) :
    M4NativeLateBlock.CheckedLateBlock R M4LateLiteralSound.cap :=
  M4LateLiteralSound.block M4LateLiteralCertified.all_points R hR hroot

#print axioms checked_late_grid_and_zero
end PlatypusV2.M4LateLiteralVerified

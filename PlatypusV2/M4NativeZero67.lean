module

public import PlatypusV2.M4Zero67DirectD
public import PlatypusV2.M4OriginalRootSign
public import PlatypusV2.M4ActualGridRealIdentity

@[expose] public section

/-! Exact release-oriented adapter; the sharp endpoint is the original
Cutoff payoff, not an enclosure treated as a premise. Stage alongside the
canonical factored sources only. -/
namespace PlatypusV2.M4NativeZero67
open Set

theorem actual_zero_67 (R t x : ℝ) (hR : 1 < R) (hroot : R^3=R^2+1)
    (ht : t ∈ Ico (67/256:ℝ) 1) (hx : 0 ≤ x) :
    M4Cutoff.payoff (1-t) (Real.log R/(1-t)) x ≤ 0 :=
  M4Zero67DirectD.zero_from_signed_67 R t x hR hroot
    (M4OriginalRootSign.actual_F67_negative R hR hroot) ht hx

theorem native_zero_67 (R t x : ℝ) (hR : 1 < R) (hroot : R^3=R^2+1)
    (ht : t ∈ Ico (67/256:ℝ) 1) (hx : 0 ≤ x) :
    M4ActualGrid.F.real t x (Real.log R) ≤ 0 := by
  have hw : 0 < Real.log R/(1-t) :=
    div_pos (Real.log_pos hR) (sub_pos.mpr ht.2)
  rw [M4ActualGrid.F_real_eq t x _ hw]
  exact actual_zero_67 R t x hR hroot ht hx

#print axioms actual_zero_67
#print axioms native_zero_67
end PlatypusV2.M4NativeZero67

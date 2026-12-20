module

public import PlatypusV2.M4ActualEnvelopeScalar
public import PlatypusV2.M4NativePayoffGrid67

@[expose] public section

namespace PlatypusV2.M4ActualEnvelopeNativeOrder
open Set
open M4LiteralIntegralActualEnvelope M4NativePayoffGrid67

theorem envelope_zero_tail (R : ℝ) (hR : 1 < R) (hpoly : R^3 = R^2+1)
    (t : ℝ) (ht : t ∈ Ioo (67/256:ℝ) 1) :
    actualEnvelope (Real.log R) t = 0 := by
  apply le_antisymm _ (actualEnvelope_nonneg (Real.log_pos hR) ht.2)
  unfold actualEnvelope
  apply csSup_le (actual_values_nonempty _ _)
  rintro _ ⟨z,hz,rfl⟩
  exact zero_tail R hR hpoly t z ⟨ht.1.le,ht.2⟩ hz

theorem envelope_closed_row (R : ℝ) (hR : 1 < R) (hpoly : R^3 = R^2+1)
    (j : Fin 67) (t : ℝ) (ht : t ∈ Icc ((j.val:ℝ)/256) (((j.val:ℝ)+1)/256)) :
    actualEnvelope (Real.log R) t ≤ (capQ j:ℝ) := by
  unfold actualEnvelope
  apply csSup_le (actual_values_nonempty _ _)
  rintro _ ⟨z,hz,rfl⟩
  exact closed_row R hR hpoly j t z ht hz

#print axioms envelope_zero_tail
#print axioms envelope_closed_row
end PlatypusV2.M4ActualEnvelopeNativeOrder

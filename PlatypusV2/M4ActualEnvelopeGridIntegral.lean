module

public import PlatypusV2.M4EnvelopeMeasure67
public import PlatypusV2.M4ActualEnvelopeNativeOrder

@[expose] public section

namespace PlatypusV2.M4ActualEnvelopeGridIntegral
open MeasureTheory
open scoped Interval
open M4ActualEnvelopeNativeOrder M4LiteralIntegralActualEnvelope M4NativePayoffGrid67

theorem actual_integral_le_grid67_cost (R : ℝ) (hR : 1 < R) (hpoly : R^3 = R^2+1) :
    (∫ t in 0..1, actualEnvelope (Real.log R) t) ≤ (∑ j : Fin 67, (capQ j:ℝ))/256 :=
  M4EnvelopeMeasure67.envelope_integral_le_cells67 _ _
    (actualEnvelope_continuousOn (Real.log_pos hR) (by norm_num))
    (envelope_zero_tail R hR hpoly) (envelope_closed_row R hR hpoly)

#print axioms actual_integral_le_grid67_cost
end PlatypusV2.M4ActualEnvelopeGridIntegral

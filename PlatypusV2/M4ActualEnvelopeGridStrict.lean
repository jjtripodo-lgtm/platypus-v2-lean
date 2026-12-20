module
public import PlatypusV2.M4ActualEnvelopeGridIntegral
public import PlatypusV2.M4Grid67ExactBudget

public section
namespace PlatypusV2.M4ActualEnvelopeGridIntegral
open MeasureTheory M4NativePayoffGrid67 M4LiteralIntegralActualEnvelope
open scoped Interval

theorem actual_integral_lt_point002_bits (R : ℝ) (hR : 1 < R) (hpoly : R^3 = R^2+1) :
    (∫ t in 0..1, actualEnvelope (Real.log R) t) < Real.log 2/500 := by
  have hcost : (∑ j : Fin 67, (capQ j:ℝ))/256 =
      ∑ j : Fin 67, (capQ j:ℝ) * (right j-left j) := by
    rw [div_eq_mul_inv, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    unfold left right
    ring
  exact (actual_integral_le_grid67_cost R hR hpoly).trans_lt
    (hcost.symm ▸ M4Grid67ExactBudget.step_cost_lt_point002_bits)

#print axioms actual_integral_lt_point002_bits
end PlatypusV2.M4ActualEnvelopeGridIntegral

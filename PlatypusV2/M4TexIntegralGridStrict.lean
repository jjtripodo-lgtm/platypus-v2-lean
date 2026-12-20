module
public import PlatypusV2.M4LiteralIntegralManuscriptCrosswalk
public import PlatypusV2.M4ActualEnvelopeGridStrict

public section
namespace PlatypusV2.M4LiteralIntegralManuscriptCrosswalk
open Set M4ActualEnvelopeGridIntegral M4NativePayoffGrid67
open scoped Interval

theorem tex_integral_lt_point002_bits (R : ℝ) (hR : 1 < R) (hpoly : R^3 = R^2+1) :
    (∫ t in 0..1, texEnvelope (Real.log R) t) < Real.log 2/500 := by
  rw [tex_integral_eq_actual (Real.log R) (Real.log_pos hR) (67/256)
    (by norm_num) (by norm_num) (fun t ht z hz =>
      zero_tail R hR hpoly t z ⟨ht.1.le,ht.2⟩ hz)]
  exact actual_integral_lt_point002_bits R hR hpoly

#print axioms tex_integral_lt_point002_bits
end PlatypusV2.M4LiteralIntegralManuscriptCrosswalk

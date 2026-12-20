module

public import PlatypusV2.M4Grid67CapBatch0
public import PlatypusV2.M4Grid67CapBatch1
public import PlatypusV2.M4Grid67CapBatch2
public import PlatypusV2.M4Grid67CapBatch3
public import PlatypusV2.M4Grid67CapBatch4
public import PlatypusV2.M4Grid67CapBatch5
public import PlatypusV2.M4Grid67CapBatch6
public import PlatypusV2.M4Grid67CapBatch7
public import PlatypusV2.M4RationalEvaluatorSound
public import Mathlib.Tactic.FinCases

@[expose] public section

/-! Exact cost of the original grid. No integral comparison, physical
optimization, capacity claim, or approximation theorem is stated here. -/
namespace PlatypusV2.M4Grid67ExactBudget
open scoped BigOperators
open M4NativePayoffGrid67

theorem cap_eq_literal (j : Fin 67) : capQ j = literal j := by
  fin_cases j
  · exact cap0_eq
  · exact cap1_eq
  · exact cap2_eq
  · exact cap3_eq
  · exact cap4_eq
  · exact cap5_eq
  · exact cap6_eq
  · exact cap7_eq
  · exact cap8_eq
  · exact cap9_eq
  · exact cap10_eq
  · exact cap11_eq
  · exact cap12_eq
  · exact cap13_eq
  · exact cap14_eq
  · exact cap15_eq
  · exact cap16_eq
  · exact cap17_eq
  · exact cap18_eq
  · exact cap19_eq
  · exact cap20_eq
  · exact cap21_eq
  · exact cap22_eq
  · exact cap23_eq
  · exact cap24_eq
  · exact cap25_eq
  · exact cap26_eq
  · exact cap27_eq
  · exact cap28_eq
  · exact cap29_eq
  · exact cap30_eq
  · exact cap31_eq
  · exact cap32_eq
  · exact cap33_eq
  · exact cap34_eq
  · exact cap35_eq
  · exact cap36_eq
  · exact cap37_eq
  · exact cap38_eq
  · exact cap39_eq
  · exact cap40_eq
  · exact cap41_eq
  · exact cap42_eq
  · exact cap43_eq
  · exact cap44_eq
  · exact cap45_eq
  · exact cap46_eq
  · exact cap47_eq
  · exact cap48_eq
  · exact cap49_eq
  · exact cap50_eq
  · exact cap51_eq
  · exact cap52_eq
  · exact cap53_eq
  · exact cap54_eq
  · exact cap55_eq
  · exact cap56_eq
  · exact cap57_eq
  · exact cap58_eq
  · exact cap59_eq
  · exact cap60_eq
  · exact cap61_eq
  · exact cap62_eq
  · exact cap63_eq
  · exact cap64_eq
  · exact cap65_eq
  · exact cap66_eq

theorem rational_step_cost :
    ((∑ j : Fin 67, capQ j)/256 : ℚ) =
      (90488448137246593031:ℚ)/65536000000000000000000 := by
  simpa only [cap_eq_literal] using literal_sum

theorem real_step_cost :
    (∑ j : Fin 67, (capQ j:ℝ) * (right j-left j)) =
      (90488448137246593031:ℝ)/65536000000000000000000 := by
  have hsum : (∑ j : Fin 67, (capQ j:ℝ))/256 =
      (90488448137246593031:ℝ)/65536000000000000000000 := by
    have h := congrArg (fun q : ℚ => (q:ℝ)) rational_step_cost
    push_cast at h
    exact h
  have heq : (∑ j : Fin 67, (capQ j:ℝ) * (right j-left j)) =
      (∑ j : Fin 67, (capQ j:ℝ))/256 := by
    rw [div_eq_mul_inv, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    unfold left right
    ring
  exact heq.trans hsum

theorem log_two_lower : (56:ℝ)/81 ≤ Real.log 2 := by
  have hr : (56:ℚ)/81 ≤ M4RationalInterpreter.logLo 2 := by decide +kernel
  have hR : (56:ℝ)/81 ≤ (M4RationalInterpreter.logLo 2:ℝ) := by
    have h : (((56:ℚ)/81:ℚ):ℝ) ≤ (M4RationalInterpreter.logLo 2:ℝ) := Rat.cast_le.mpr hr
    push_cast at h
    exact h
  exact hR.trans (M4RationalInterpreter.logPoint_sound 2 (by norm_num)).1

/-- Strict excess threshold for the exact original step cap, in nats. -/
theorem step_cost_lt_point002_bits :
    (∑ j : Fin 67, (capQ j:ℝ) * (right j-left j)) < Real.log 2/500 := by
  rw [real_step_cost]
  have h : (90488448137246593031:ℝ)/65536000000000000000000 <
      ((56:ℝ)/81)/500 := by norm_num
  exact h.trans_le (div_le_div_of_nonneg_right log_two_lower (by norm_num))

#print axioms cap_eq_literal
#print axioms real_step_cost
#print axioms log_two_lower
#print axioms step_cost_lt_point002_bits
end PlatypusV2.M4Grid67ExactBudget

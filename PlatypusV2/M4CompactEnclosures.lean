module

public import PlatypusV2.M4CompactArithmetic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

@[expose] public section

namespace PlatypusV2.M4CompactCertificate

theorem exp_rational_enclosure (n : ℕ) (hn : 0 < n) (x : ℚ)
    (hx : |x| ≤ 1) :
    |Real.exp (x:ℝ) - (expCenter n x : ℝ)| ≤ (expRadius n x : ℝ) := by
  have hx' : |(x:ℝ)| ≤ 1 := by exact_mod_cast hx
  have h := Real.exp_bound hx' hn
  simpa [expCenter,expRadius] using h

/-- The rational exponential upper endpoint for a real input bracket.
Its lower endpoint is handled separately, not by untracked positivity. -/
theorem exp_upper_of_bracket (n : ℕ) (hn : 0 < n) (x : ℝ) (u : ℚ)
    (hx : x ≤ (u:ℝ)) (hu : |u| ≤ 1) :
    Real.exp x ≤ ((expCenter n u + expRadius n u : ℚ):ℝ) := by
  have h := (abs_sub_le_iff.mp (exp_rational_enclosure n hn u hu)).1
  push_cast
  exact (Real.exp_le_exp.mpr hx).trans (by linarith)

theorem exp_lower_of_bracket (n : ℕ) (hn : 0 < n) (x : ℝ) (l : ℚ)
    (hx : (l:ℝ) ≤ x) (hl : |l| ≤ 1) :
    ((expCenter n l - expRadius n l : ℚ):ℝ) ≤ Real.exp x := by
  have h := (abs_sub_le_iff.mp (exp_rational_enclosure n hn l hl)).2
  push_cast
  exact (show (expCenter n l :ℝ) - expRadius n l ≤ Real.exp (l:ℝ) by linarith).trans
    (Real.exp_le_exp.mpr hx)

#print axioms exp_rational_enclosure
#print axioms exp_upper_of_bracket
#print axioms exp_lower_of_bracket

theorem log_rational_enclosure (n : ℕ) (w : ℚ) (hw₀ : 0 ≤ w) (hw₁ : w < 1) :
    (logCenter n w : ℝ) ≤ (1/2)*Real.log ((1+(w:ℝ))/(1-(w:ℝ))) ∧
      (1/2)*Real.log ((1+(w:ℝ))/(1-(w:ℝ))) ≤
        ((logCenter n w + logRadius n w : ℚ):ℝ) := by
  have h₀ : 0 ≤ (w:ℝ) := by exact_mod_cast hw₀
  have h₁ : (w:ℝ) < 1 := by exact_mod_cast hw₁
  constructor
  · simpa [logCenter] using Real.sum_range_le_log_div h₀ h₁ n
  · simpa [logCenter,logRadius] using Real.log_div_le_sum_range_add h₀ h₁ n

#print axioms log_rational_enclosure

end PlatypusV2.M4CompactCertificate

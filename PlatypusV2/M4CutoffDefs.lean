module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

/-! Proof development for the named mathematical module.

 -/
namespace PlatypusV2.M4Cutoff

noncomputable def damp (x : ℝ) : ℝ := x*Real.exp (-x)
noncomputable def beadSlope (x : ℝ) : ℝ := 9*damp x/(1-Real.exp (-3*x))

noncomputable def L (x : ℝ) : ℝ := x - Real.log (Real.exp (3*x)+2)
noncomputable def H (x : ℝ) : ℝ := Real.log (Real.exp (3*x)+2) - 3*x + 6*x/(Real.exp (3*x)+2)
noncomputable def A (r x : ℝ) : ℝ := beadSlope x * Real.exp ((1-r)*L x)
noncomputable def payoff (r y x : ℝ) : ℝ :=
  A r y / r * (Real.exp (r*L x) - Real.exp (r*L y)) + H y - H x

#print axioms payoff
end PlatypusV2.M4Cutoff

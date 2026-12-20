module
public import PlatypusV2.StableNumerals

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

local notation "r2ₛ" => (@OfNat.ofNat ℝ 2 (@instOfNatAtLeastTwo ℝ 2 Real.instNatCast PlatypusV2.StableNumerals.two))
local notation "r3ₛ" => (@OfNat.ofNat ℝ 3 (@instOfNatAtLeastTwo ℝ 3 Real.instNatCast PlatypusV2.StableNumerals.three))
local notation "r6ₛ" => (@OfNat.ofNat ℝ 6 (@instOfNatAtLeastTwo ℝ 6 Real.instNatCast PlatypusV2.StableNumerals.six))

/-! Proof development for the named mathematical module.

 -/
namespace PlatypusV2.M4Cutoff

noncomputable def damp (x : ℝ) : ℝ := x*Real.exp (-x)
noncomputable def beadSlope (x : ℝ) : ℝ := 9*damp x/(1-Real.exp (-3*x))

noncomputable def L (x : ℝ) : ℝ := x - Real.log (Real.exp (r3ₛ*x)+r2ₛ)
noncomputable def H (x : ℝ) : ℝ := Real.log (Real.exp (r3ₛ*x)+r2ₛ) - r3ₛ*x + r6ₛ*x/(Real.exp (r3ₛ*x)+r2ₛ)
noncomputable def A (r x : ℝ) : ℝ := beadSlope x * Real.exp ((1-r)*L x)
noncomputable def payoff (r y x : ℝ) : ℝ :=
  A r y / r * (Real.exp (r*L x) - Real.exp (r*L y)) + H y - H x

#print axioms payoff
end PlatypusV2.M4Cutoff

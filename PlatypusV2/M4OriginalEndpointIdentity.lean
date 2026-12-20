module

public import PlatypusV2.M4CutoffDefs
public import PlatypusV2.M4DirectBoundary
public import Mathlib.Tactic.NormNum

@[expose] public section

/-! Proof development for the named mathematical module.

 -/
namespace PlatypusV2.M4OriginalEndpointIdentity
open M4Cutoff M4DirectBoundary

theorem L_normalized (x : ℝ) :
    L x = -2*x-Real.log (1+2*Real.exp (-3*x)) := by
  have he := Real.exp_pos (3*x)
  have hp : 0 < 1+2*Real.exp (-3*x) := by positivity
  have hh : Real.exp (3*x)+2 = Real.exp (3*x)*(1+2*Real.exp (-3*x)) := by
    rw [show -3*x = -(3*x) by ring,Real.exp_neg]
    field_simp [he.ne']
  rw [L,hh,Real.log_mul he.ne' hp.ne',Real.log_exp]
  ring

theorem H_normalized (x : ℝ) :
    H x = Real.log (1+2*Real.exp (-3*x)) +
      6*x*Real.exp (-3*x)/(1+2*Real.exp (-3*x)) := by
  have he := Real.exp_pos (3*x)
  have hp : 0 < 1+2*Real.exp (-3*x) := by positivity
  have hh : Real.exp (3*x)+2 = Real.exp (3*x)*(1+2*Real.exp (-3*x)) := by
    rw [show -3*x = -(3*x) by ring,Real.exp_neg]
    field_simp [he.ne']
  rw [H,hh,Real.log_mul he.ne' hp.ne',Real.log_exp]
  have hp' : 0 < 1+2*(Real.exp (3*x))⁻¹ := by positivity
  rw [show -3*x = -(3*x) by ring,Real.exp_neg] at hp ⊢
  field_simp [he.ne',hp'.ne']
  ring

theorem actual_endpoint_eq (a : ℝ) :
    payoff (189/256) (a/(189/256)) 0 = normalizedEndpoint a := by
  let r : ℝ := 189/256
  let w := a/r
  change payoff r w 0 = _
  unfold payoff A beadSlope damp
  rw [show L 0 = -Real.log 3 by norm_num [L],
    show H 0 = Real.log 3 by norm_num [H],
    L_normalized w,H_normalized w]
  change _ = 9*w*Real.exp (-w)*Real.exp ((1-r)*(-2*w-Real.log (1+2*Real.exp (-3*w))))/
    ((1-Real.exp (-3*w))*r) *
    (Real.exp (-r*Real.log 3)-Real.exp (r*(-2*w-Real.log (1+2*Real.exp (-3*w))))) +
    (Real.log (1+2*Real.exp (-3*w))+6*w*Real.exp (-3*w)/(1+2*Real.exp (-3*w)))-Real.log 3
  rw [show r*(-Real.log 3) = -r*Real.log 3 by ring]
  rw [← div_div]
  ring

#print axioms L_normalized
#print axioms H_normalized
#print axioms actual_endpoint_eq
end PlatypusV2.M4OriginalEndpointIdentity

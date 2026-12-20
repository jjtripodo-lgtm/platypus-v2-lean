module

public import PlatypusV2.M4CutoffDefs
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Proof development for the named mathematical module.


 -/
namespace PlatypusV2.M4Cutoff
open Set

theorem L_derivative (x : ℝ) :
    HasDerivAt L (1-3*Real.exp (3*x)/(Real.exp (3*x)+2)) x := by
  have hq := ((hasDerivAt_id x).const_mul 3).exp
  have hn : Real.exp (3*x)+2 ≠ 0 := by positivity
  have hh := (hasDerivAt_id x).sub ((hq.add_const 2).log hn)
  convert hh using 1
  · rfl
  · simp only [id_eq, mul_one]
    ring

theorem L_strictAntitone : StrictAntiOn L (Ioi 0) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioi 0)
  · intro x _
    exact (L_derivative x).continuousAt.continuousWithinAt
  · intro x hx
    have hx' : 0 < x := interior_subset hx
    rw [(L_derivative x).deriv]
    have hq := Real.one_lt_exp_iff.mpr (show 0 < 3*x by positivity)
    have h : (1 : ℝ) < 3*Real.exp (3*x)/(Real.exp (3*x)+2) := by
      apply (lt_div_iff₀ (by positivity)).2
      linarith
    linarith

theorem H_derivative (x : ℝ) :
    HasDerivAt H (-18*x*Real.exp (3*x)/(Real.exp (3*x)+2)^2) x := by
  let q := Real.exp (3*x)
  have hq := ((hasDerivAt_id x).const_mul 3).exp
  have hn : q+2 ≠ 0 := by dsimp [q]; positivity
  have h3 := (hasDerivAt_id x).const_mul 3
  have h6 := (hasDerivAt_id x).const_mul 6
  have hh := (((hq.add_const 2).log hn).sub h3).add (h6.div (hq.add_const 2) hn)
  convert hh using 1
  · rfl
  · simp only [id_eq, mul_one]
    change -18*x*q/(q+2)^2 = q*3/(q+2)-3 +
        (6*(q+2)-6*x*(q*3))/(q+2)^2
    field_simp [hn]
    ring

theorem slope_identity (x : ℝ) (hx : 0 < x) :
    (1-3*Real.exp (3*x)/(Real.exp (3*x)+2))*Real.exp (L x)*beadSlope x =
       -18*x*Real.exp (3*x)/(Real.exp (3*x)+2)^2 := by
  let q := Real.exp (3*x)
  have hp : 0 < q+2 := by dsimp [q]; positivity
  have hq : 1 < q := Real.one_lt_exp_iff.mpr (by positivity)
  have hq₀ : q ≠ 0 := by linarith
  have hq₁ : q-1 ≠ 0 := by linarith
  have hd : 1-q⁻¹ ≠ 0 := by
    intro h
    have hh : 0 < (1 - q⁻¹)*q := by
      rw [sub_mul, one_mul, inv_mul_cancel₀ hq₀]
      linarith
    rw [h,zero_mul] at hh
    exact (lt_irrefl _ hh)
  unfold L beadSlope damp
  rw [Real.exp_sub, Real.exp_log hp, Real.exp_neg,
    show -3*x = -(3*x) by ring, Real.exp_neg]
  change (1-3*q/(q+2))*(Real.exp x/(q+2))*(9*(x*(Real.exp x)⁻¹)/(1-q⁻¹)) =
    -18*x*q/(q+2)^2
  field_simp [hp.ne',hq₀,hq₁,hd,(Real.exp_pos x).ne']
  ring

theorem payoff_derivative (r y x : ℝ) (hr : 0 < r) (hx : 0 < x) :
    HasDerivAt (payoff r y)
      ((1-3*Real.exp (3*x)/(Real.exp (3*x)+2)) * Real.exp (r*L x) *
        (A r y - A r x)) x := by
  have he := ((L_derivative x).const_mul r).exp
  have hh := (((he.sub_const (Real.exp (r*L y))).const_mul (A r y/r)).add_const (H y)).sub
    (H_derivative x)
  convert hh using 1
  · rfl
  · have heprod : Real.exp (r*L x) * Real.exp ((1-r)*L x) = Real.exp (L x) := by
      rw [← Real.exp_add, show r*L x + (1-r)*L x = L x by ring]
    change (1-3*Real.exp (3*x)/(Real.exp (3*x)+2))*Real.exp (r*L x)*(A r y-A r x) =
      A r y/r*(Real.exp (r*L x)*(r*(1-3*Real.exp (3*x)/(Real.exp (3*x)+2)))) -
        (-18*x*Real.exp (3*x)/(Real.exp (3*x)+2)^2)
    rw [← slope_identity x hx]
    have hactual : Real.exp (r*L x) * A r x = Real.exp (L x)*beadSlope x := by
      unfold A
      rw [mul_left_comm, heprod, mul_comm]
    calc
      _ = A r y*(1-3*Real.exp (3*x)/(Real.exp (3*x)+2))*Real.exp (r*L x) -
          (1-3*Real.exp (3*x)/(Real.exp (3*x)+2))*(Real.exp (r*L x)*A r x) := by ring
      _ = _ := by rw [hactual]; field_simp [hr.ne']

#print axioms L_derivative
#print axioms L_strictAntitone
#print axioms H_derivative
#print axioms slope_identity
#print axioms payoff_derivative
end PlatypusV2.M4Cutoff

module

public import PlatypusV2.M4ActualGridRealIdentity
public import PlatypusV2.M4CutoffVertical

@[expose] public section

namespace PlatypusV2.M4ActualGrid
open M4RationalInterpreter

theorem F_vertical_derivative (t y a : ℝ) (hw : 0 < a/(1-t)) :
    HasDerivAt (fun x => F.real t x a) (Fy.real t y a) y := by
  let R := 1-t
  let W := a/R
  have hF : (fun x => F.real t x a) = M4Cutoff.payoff R W := by
    funext x
    exact F_real_eq t x a hw
  rw [hF]
  have he := ((M4Cutoff.L_derivative y).const_mul R).exp
  have hh := (((he.sub_const (Real.exp (R*M4Cutoff.L W))).const_mul
    (M4Cutoff.A R W/R)).add_const (M4Cutoff.H W)).sub (M4Cutoff.H_derivative y)
  change HasDerivAt (M4Cutoff.payoff R W) _ y at hh
  refine hh.congr_deriv ?_
  simp only [Fy,K,v,z,L,r,w,slope,ell,Expr.real,mul_one_div]
  simp only [M4Cutoff.A,R,W]
  rw [slope_alt _ hw,L_alt (a/(1-t)),L_alt y]
  ring

#print axioms F_vertical_derivative

end PlatypusV2.M4ActualGrid

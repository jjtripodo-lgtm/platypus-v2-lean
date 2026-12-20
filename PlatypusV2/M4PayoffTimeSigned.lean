module

public import PlatypusV2.M4BoundaryCoeff
public import PlatypusV2.M4CutoffShape

@[expose] public section

namespace PlatypusV2.M4BoundaryZero
open M4IntervalTail M4CutoffShape

theorem payoff_signed_derivative (t y a : ℝ) (ha : 0 < a) (ht : t < 1) :
    let r := 1-t
    let w := a/r
    let s := M4Cutoff.L y-M4Cutoff.L w
    HasDerivAt (fun u => M4Cutoff.payoff (1-u) (a/(1-u)) y)
      (coeff a t*Real.exp (r*M4Cutoff.L y)*
        (-s+(1+w*D r w)/r*(1-Real.exp (-(r*s))))) t := by
  let R := fun x : ℝ => 1-x
  let W := fun x => a/R x
  have hp : 0 < R t := sub_pos.mpr ht
  have hwp : 0 < W t := div_pos ha hp
  have hR : HasDerivAt R (-1) t := by
    simpa [R] using (hasDerivAt_id t).const_sub 1
  have hW : HasDerivAt W (W t/R t) t := by
    convert (hasDerivAt_const t a).div hR hp.ne' using 1
    simp only [W]
    field_simp [hp.ne']
    ring
  have hL := (M4Cutoff.L_derivative (W t)).comp t hW
  have hH := (M4Cutoff.H_derivative (W t)).comp t hW
  have hv := (hR.mul_const (M4Cutoff.L y)).exp
  have hv0 := (hR.mul hL).exp
  have hC := coeff_derivative a t ha ht
  have hh := (((hC.mul (hv.sub hv0)).add hH).sub_const (M4Cutoff.H y))
  change HasDerivAt (fun u => M4Cutoff.payoff (R u) (W u) y) _ t at hh
  refine hh.congr_deriv ?_
  have hcanc : -(18*W t*Real.exp (3*W t)/(Real.exp (3*W t)+2)^2) =
      coeff a t * R t * Real.exp (R t*M4Cutoff.L (W t)) *
        (1-3*Real.exp (3*W t)/(Real.exp (3*W t)+2)) := by
    unfold coeff
    change -(18*W t*Real.exp (3*W t)/(Real.exp (3*W t)+2)^2) =
      M4Cutoff.A (R t) (W t)/R t * R t * Real.exp (R t*M4Cutoff.L (W t)) *
        (1-3*Real.exp (3*W t)/(Real.exp (3*W t)+2))
    rw [div_mul_cancel₀ _ hp.ne',M4Cutoff.A]
    rw [mul_assoc (M4Cutoff.beadSlope _) (Real.exp ((1-R t)*M4Cutoff.L (W t)))
      (Real.exp (R t*M4Cutoff.L (W t)))]
    have heprod : Real.exp ((1-R t)*M4Cutoff.L (W t)) *
        Real.exp (R t*M4Cutoff.L (W t)) = Real.exp (M4Cutoff.L (W t)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [heprod]
    calc
      _ = -18*W t*Real.exp (3*W t)/(Real.exp (3*W t)+2)^2 := by ring
      _ = _ := (M4Cutoff.slope_identity _ hwp).symm.trans (by ring)
  simp only [Pi.sub_apply, Function.comp_apply, Pi.mul_apply, neg_one_mul]
  rw [show -18*W t*Real.exp (3*W t)/(Real.exp (3*W t)+2)^2 =
    -(18*W t*Real.exp (3*W t)/(Real.exp (3*W t)+2)^2) by ring,hcanc]
  have hExp : Real.exp (R t*M4Cutoff.L (W t)) = Real.exp (R t*M4Cutoff.L y) *
      Real.exp (-(R t*(M4Cutoff.L y-M4Cutoff.L (W t)))) := by
    rw [← Real.exp_add]
    congr 1
    ring
  change _ = coeff a t*Real.exp (R t*M4Cutoff.L y)*
    (-(M4Cutoff.L y-M4Cutoff.L (W t))+(1+W t*D (R t) (W t))/R t*
      (1-Real.exp (-(R t*(M4Cutoff.L y-M4Cutoff.L (W t))))))
  rw [hExp]
  dsimp only [R,W,D,q,curvatureAux]
  ring

#print axioms payoff_signed_derivative
end PlatypusV2.M4BoundaryZero

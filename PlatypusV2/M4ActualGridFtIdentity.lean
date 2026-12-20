module

public import PlatypusV2.M4ActualGridRealIdentity
public import PlatypusV2.M4CutoffVertical
public import PlatypusV2.M4TailCoeffCore

@[expose] public section

namespace PlatypusV2.M4ActualGrid
open Filter Set
open scoped Topology
open M4IntervalTail M4RationalInterpreter

noncomputable def coeff (a t : ℝ) :=
  M4Cutoff.A (1-t) (a/(1-t))/(1-t)

theorem coeff_derivative (a t : ℝ) (ha : 0 < a) (ht : t < 1) :
    HasDerivAt (coeff a)
      (coeff a t * (M4Cutoff.L (a/(1-t)) +
        curvatureAux (1-t) (a/(1-t)) (Real.exp (3*(a/(1-t))))*(a/(1-t))/(1-t) +
          1/(1-t))) t := by
  let ell := fun u : ℝ => logTailScale a u - (u-1)*Real.log 3
  have hmain := hasDerivAt_logTailScale a t ha ht
  have hr := ((hasDerivAt_id t).sub_const 1).mul_const (Real.log 3)
  have he := (hmain.sub hr).exp
  have hlocal (u : ℝ) (hu : u < 1) : Real.exp (ell u) = coeff a u := by
    have hw : 0 < a/(1-u) := div_pos ha (sub_pos.mpr hu)
    have hp := tailScale_pos a u ha hu
    calc
      _ = Real.exp (logTailScale a u) * Real.exp (-((u-1)*Real.log 3)) := by
        dsimp [ell]
        rw [sub_eq_add_neg,Real.exp_add]
      _ = _ := by
        rw [← log_tailScale_eq a u ha hu,Real.exp_log hp]
        unfold tailScale coeff M4Cutoff.A
        dsimp only
        rw [logBead_equiv,slope_alt _ hw,mul_assoc,← Real.exp_add]
        rw [show -(1-u)*Real.log 3 + -((u-1)*Real.log 3) = 0 by ring,Real.exp_zero,mul_one]
        rfl
  have hev : (fun u => Real.exp (ell u)) =ᶠ[𝓝 t] coeff a := by
    filter_upwards [Iio_mem_nhds ht] with u hu
    exact hlocal u hu
  have hh := he.congr_of_eventuallyEq hev.symm
  change HasDerivAt (coeff a) _ t at hh
  refine hh.congr_deriv ?_
  simp only [id_eq,one_mul]
  change Real.exp (ell t) * (( (1-t)*(logBead (a/(1-t)) (Real.exp (3*(a/(1-t))))+
      Real.log 3) + (a/(1-t))*curvatureAux (1-t) (a/(1-t))
        (Real.exp (3*(a/(1-t)))) + 1)/(1-t)-Real.log 3) = _
  rw [hlocal t ht,logBead_equiv,M4Cutoff.L]
  field_simp [show 1-t ≠ 0 by linarith]
  ring

theorem F_temporal_derivative (t y a : ℝ) (ha : 0 < a) (ht : t < 1) :
    HasDerivAt (fun x => F.real x y a) (Ft.real t y a) t := by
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
  have hev : (fun u => M4Cutoff.payoff (R u) (W u) y) =ᶠ[𝓝 t]
      (fun u => F.real u y a) := by
    filter_upwards [Iio_mem_nhds ht] with u hu
    exact (F_real_eq u y a (div_pos ha (sub_pos.mpr hu))).symm
  have hh' := hh.congr_of_eventuallyEq hev.symm
  change HasDerivAt (fun u => F.real u y a) _ t at hh'
  refine hh'.congr_deriv ?_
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
  simp only [Pi.sub_apply,Function.comp_apply, Pi.mul_apply, neg_one_mul] at *
  rw [show -18*W t*Real.exp (3*W t)/(Real.exp (3*W t)+2)^2 =
    -(18*W t*Real.exp (3*W t)/(Real.exp (3*W t)+2)^2) by ring,hcanc]
  simp only [Ft,Kp,K,v,v0,z,L,r,w,ell,slope,curvature,Expr.real,mul_one_div,← sub_eq_add_neg,Rat.cast_ofNat,Rat.cast_neg,Rat.cast_one]
  rw [← L_alt y,← L_alt (a/(1-t)),← slope_alt _ hwp]
  simp only [R,W,coeff,M4Cutoff.A,curvatureAux]
  ring

#print axioms coeff_derivative
#print axioms F_temporal_derivative
end PlatypusV2.M4ActualGrid

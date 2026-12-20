module

public import PlatypusV2.M4AnchorJoin
public import PlatypusV2.M4TailCoeffCore

@[expose] public section

namespace PlatypusV2.M4BoundaryZero
open Filter Set M4IntervalTail M4CutoffShape
open scoped Topology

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
        rw [logBead_equiv,slope_closed _ hw,mul_assoc,← Real.exp_add]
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

#print axioms coeff_derivative
end PlatypusV2.M4BoundaryZero

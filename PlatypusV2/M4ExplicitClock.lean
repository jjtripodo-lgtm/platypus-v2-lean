module
public import PlatypusV2.StableNumerals
public import PlatypusV2.M4ActualGridFtIdentity

@[expose] public section

local notation "r2ₛ" => (@OfNat.ofNat ℝ 2 (@instOfNatAtLeastTwo ℝ 2 Real.instNatCast PlatypusV2.StableNumerals.two))
local notation "r3ₛ" => (@OfNat.ofNat ℝ 3 (@instOfNatAtLeastTwo ℝ 3 Real.instNatCast PlatypusV2.StableNumerals.three))
local notation "r9ₛ" => (@OfNat.ofNat ℝ 9 (@instOfNatAtLeastTwo ℝ 9 Real.instNatCast PlatypusV2.StableNumerals.nine))
namespace PlatypusV2.M4ExplicitClock
open M4Cutoff
noncomputable def y (a t : ℝ) := a/(1-t)
noncomputable def q (a t : ℝ) := Real.exp (r3ₛ*y a t)
noncomputable def l (a t : ℝ) := Real.exp (-(1-t)*L (y a t))
noncomputable def b (a t : ℝ) := r2ₛ*(q a t-1)/(q a t+r2ₛ)
noncomputable def phi (a t : ℝ) := l a t*b a t/b a 0
noncomputable def w (a t : ℝ) := phi a t-l a t
noncomputable def correction (a t : ℝ) := r9ₛ*q a t*y a t/((1-t)*(q a t+r2ₛ)*(q a t-1))
noncomputable def c (a t : ℝ) := correction a t-H (y a t)

theorem yDer (a t : ℝ) (ht : t < 1) :
    HasDerivAt (y a) (y a t/(1-t)) t := by
  have hr : HasDerivAt (fun u : ℝ => 1-u) (-1) t := by
    simpa using (hasDerivAt_id t).const_sub 1
  convert (hasDerivAt_const t a).div hr (sub_pos.mpr ht).ne' using 1
  · rfl
  · unfold y
    field_simp [show 1-t ≠ 0 by linarith]
    ring

theorem lDer (a t : ℝ) (ht : t < 1) :
    HasDerivAt (l a) (-H (y a t)*l a t) t := by
  have hr : HasDerivAt (fun u : ℝ => -(1-u)) 1 t := by
    convert ((hasDerivAt_id t).const_sub 1).neg using 1
    · rfl
    · norm_num
  have hh := (hr.mul ((L_derivative (y a t)).comp t (yDer a t ht))).exp
  apply hh.congr_deriv
  change l a t * (1 * L (y a t) + -(1-t)*((1-3*q a t/(q a t+2))*(y a t/(1-t)))) = -H (y a t)*l a t
  simp only [H,L,q]
  field_simp [show 1-t ≠ 0 by linarith]
  ring

theorem bDer (a t : ℝ) (ha : 0 < a) (ht : t < 1) :
    HasDerivAt (b a) (correction a t*b a t) t := by
  have hq := ((yDer a t ht).const_mul 3).exp
  change HasDerivAt (q a) (Real.exp (3*y a t)*(3*(y a t/(1-t)))) t at hq
  have hp : 1 < q a t := Real.one_lt_exp_iff.mpr (by
    unfold y
    exact mul_pos (by norm_num) (div_pos ha (sub_pos.mpr ht)))
  have hd : q a t+2 ≠ 0 := by linarith
  have he : q a t-1 ≠ 0 := by linarith
  have hh := (((hq.sub_const 1).const_mul 2).div (hq.add_const 2) hd)
  apply hh.congr_deriv
  change (2 * (Real.exp (3 * y a t) * (3 * (y a t / (1-t)))) * (q a t + 2) -
    2 * (q a t - 1) * (Real.exp (3 * y a t) * (3 * (y a t / (1-t)))))/(q a t + 2)^2 = _
  change (2 * (q a t * (3 * (y a t / (1-t)))) * (q a t + 2) -
    2 * (q a t - 1) * (q a t * (3 * (y a t / (1-t)))))/(q a t + 2)^2 = _
  unfold correction b
  field_simp [hd,he,show 1-t ≠ 0 by linarith]
  ring

theorem phiDer (a t : ℝ) (ha : 0 < a) (ht : t < 1) :
    HasDerivAt (phi a) (c a t*phi a t) t := by
  apply (((lDer a t ht).mul (bDer a t ha ht)).div_const (b a 0)).congr_deriv
  simp only [c,phi]
  ring

theorem wDer (a t : ℝ) (ha : 0 < a) (ht : t < 1) :
    HasDerivAt (w a) (c a t*phi a t+H (y a t)*l a t) t := by
  exact ((phiDer a t ha ht).sub (lDer a t ht)).congr_deriv (by ring)

theorem calibration (a t : ℝ) (ha : 0 < a) (ht : t < 1) :
    correction a t = M4ActualGrid.coeff a t * Real.exp ((1-t)*L (y a t)) := by
  have hr : 1-t ≠ 0 := (sub_pos.mpr ht).ne'
  have hy : 0 < y a t := div_pos ha (sub_pos.mpr ht)
  have hq : 1 < q a t := Real.one_lt_exp_iff.mpr (mul_pos (by norm_num) hy)
  have hq1 : q a t-1 ≠ 0 := by linarith
  have hq2 : q a t+2 ≠ 0 := by linarith
  have hs := slope_identity (y a t) hy
  change (1-3*q a t/(q a t+2))*Real.exp (L (y a t))*beadSlope (y a t) =
      -18*y a t*q a t/(q a t+2)^2 at hs
  have hf : 1-3*q a t/(q a t+2) = -2*(q a t-1)/(q a t+2) := by
    field_simp [hq2]
    ring
  rw [hf] at hs
  have hb : Real.exp (L (y a t))*beadSlope (y a t) =
      9*q a t*y a t/((q a t+2)*(q a t-1)) := by
    apply (mul_left_cancel₀ (show -2*(q a t-1)/(q a t+2) ≠ 0 by exact div_ne_zero (mul_ne_zero (by norm_num) hq1) hq2))
    rw [← mul_assoc,hs]
    field_simp [hq1,hq2]
    ring
  unfold M4ActualGrid.coeff A
  change correction a t = (beadSlope (y a t)*Real.exp ((1-(1-t))*L (y a t)))/(1-t)
    * Real.exp ((1-t)*L (y a t))
  rw [div_mul_eq_mul_div,mul_assoc,← Real.exp_add,
    show (1-(1-t))*L (y a t)+(1-t)*L (y a t) = L (y a t) by ring, mul_comm (beadSlope _) _,hb]
  unfold correction
  field_simp [hr,hq1,hq2]

#print axioms calibration
#print axioms phiDer
#print axioms wDer
end PlatypusV2.M4ExplicitClock

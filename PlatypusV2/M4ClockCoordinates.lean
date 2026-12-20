module
public import PlatypusV2.M4ExplicitClock
public import PlatypusV2.M4ReferenceSlope

/-! Proof development for the named mathematical module.


 -/
@[expose] public section
namespace PlatypusV2.M4ExplicitClock

private theorem legacy_binEntropy_unfold (p : ℝ) : Real.binEntropy p =
    p * Real.log p⁻¹ + (1 - p) * Real.log (1 - p)⁻¹ := by
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  simp only [Real.negMulLog_def, Real.log_inv]
  ring

open M4ReferenceSlope M4QutritProfile M4Cutoff
open Set

theorem physical_qutrit_coordinate {g : ℝ} (hg : g ∈ Ioc (0:ℝ) (1/3)) :
    ∃ z ≥ 0, Real.exp (L z) = g ∧ H z = fQ g := by
  have hg' : 3*g ∈ Ioc (0:ℝ) 1 := ⟨by linarith [hg.1],by linarith [hg.2]⟩
  obtain ⟨v,hv,_,hvb⟩ := positive_profile_parameter hg'
  let z := Real.log v
  have hvp : 0 < v := by linarith
  have hd : 0 < v^3+2 := by positivity
  have hz : 0 ≤ z := Real.log_nonneg hv
  have he : Real.exp z = v := Real.exp_log hvp
  have he3 : Real.exp (3*z) = v^3 := by
    rw [show 3*z=z+z+z by ring,Real.exp_add,Real.exp_add,he]
    ring
  refine ⟨z,hz,?_,?_⟩
  · rw [L,Real.exp_sub,he3,Real.exp_log hd,he]
    unfold beadScaled at hvb
    linarith [show 3*v/(v^3+2)=3*(v/(v^3+2)) by ring]
  · have hh := scaled_profile_agrees hv
    rw [hvb] at hh
    change fQ (3*g/3) = ternaryEntropy (tCoord v) at hh
    rw [show 3*g/3=g by ring] at hh
    rw [hh,H,he3,ternaryEntropy,legacy_binEntropy_unfold,tCoord,
      show 1-v^3/(v^3+2)=2/(v^3+2) by field_simp; ring]
    rw [Real.log_inv,Real.log_inv,Real.log_div (pow_pos hvp _).ne' hd.ne',
      Real.log_div (by norm_num : (2:ℝ) ≠ 0) hd.ne',← he3,Real.log_exp,he3]
    field_simp [hd.ne']
    ring


theorem slope_eq_payoff {a t g z : ℝ} (ha : 0 < a) (ht : t < 1)
    (hg : 0 < g) (hgz : Real.exp (L z) = g) (hfz : H z = fQ g) :
    (c a t*phi a t+H (y a t)*l a t-c a t*w a t)*g^(1-t)-fQ g-c a t
      = M4ActualGrid.F.real t z a := by
  have hh : g^(1-t) = Real.exp ((1-t)*L z) := by
    rw [Real.rpow_def_of_pos hg,← hgz,Real.log_exp,mul_comm]
  have hz : Real.exp ((1-t)*L (y a t))*l a t = 1 := by
    rw [l,← Real.exp_add,show (1-t)*L (y a t)+ -(1-t)*L (y a t)=0 by ring,Real.exp_zero]
  have hcal := calibration a t ha ht
  rw [M4ActualGrid.F_real_eq _ _ _ (div_pos ha (sub_pos.mpr ht))]
  change _ = M4ActualGrid.coeff a t *
    (Real.exp ((1-t)*L z)-Real.exp ((1-t)*L (y a t)))+H (y a t)-H z
  rw [hh,← hfz,w,c,hcal]
  calc
    _ = (M4ActualGrid.coeff a t * (Real.exp ((1-t)*L (y a t))*l a t)) *
      Real.exp ((1-t)*L z) - H z -
      (M4ActualGrid.coeff a t * Real.exp ((1-t)*L (y a t))-H (y a t)) := by ring
    _ = _ := by rw [hz]; ring

#print axioms physical_qutrit_coordinate
#print axioms slope_eq_payoff
end PlatypusV2.M4ExplicitClock

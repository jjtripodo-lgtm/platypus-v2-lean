module

public import PlatypusV2.M4AnchorJoin
public import PlatypusV2.M4Envelope

@[expose] public section

namespace PlatypusV2.M4CutoffShape
open Set M4Cutoff M4Envelope

private theorem slim_A_pos (r x : ℝ) (hx : 0 < x) : 0 < A r x := by
  unfold A
  rw [slope_closed _ hx]
  have hq : 0 < Real.exp (3*x)-1 := sub_pos.mpr (q_gt_one hx)
  positivity

private theorem base_pos (x : ℝ) (hx : 0 < x) :
    1-3*Real.exp (3*x)/(Real.exp (3*x)+2) ≤ 0 := by
  have hq : 1 < Real.exp (3*x) := q_gt_one hx
  have hd : 0 < Real.exp (3*x)+2 := by positivity
  have h : 1 ≤ 3*Real.exp (3*x)/(Real.exp (3*x)+2) := by
    apply (le_div_iff₀ hd).2
    linarith
  linarith

private theorem payoff_continuous (r w : ℝ) : Continuous (payoff r w) := by
  have hL : Continuous L := continuous_iff_continuousAt.2 fun x => (L_derivative x).continuousAt
  have hH : Continuous H := continuous_iff_continuousAt.2 fun x => (H_derivative x).continuousAt
  unfold payoff
  have he : Continuous (fun x => Real.exp (r*L x)) := Real.continuous_exp.comp (hL.const_mul r)
  exact ((continuous_const.mul (he.sub continuous_const)).add
    continuous_const).sub hH

private theorem payoff_sign_pos {r w x : ℝ} (hr : 0 < r) (hw : 0 < w) (hx : 0 < x)
    (hs : 0 ≤ logA r x-logA r w) : 0 ≤ deriv (payoff r w) x := by
  rw [logA_eq _ _ hx,logA_eq _ _ hw] at hs
  have hs' : A r w ≤ A r x := (Real.log_le_log_iff (slim_A_pos _ _ hw) (slim_A_pos _ _ hx)).mp
    (sub_nonneg.mp hs)
  rw [(payoff_derivative _ _ _ hr hx).deriv]
  exact mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonpos_of_nonneg
    (base_pos x hx) (Real.exp_pos _).le) (sub_nonpos.mpr hs')

private theorem payoff_sign_neg {r w x : ℝ} (hr : 0 < r) (hw : 0 < w) (hx : 0 < x)
    (hs : logA r x-logA r w ≤ 0) : deriv (payoff r w) x ≤ 0 := by
  rw [logA_eq _ _ hx,logA_eq _ _ hw] at hs
  have hs' : A r x ≤ A r w := (Real.log_le_log_iff (slim_A_pos _ _ hx) (slim_A_pos _ _ hw)).mp
    (sub_nonpos.mp hs)
  rw [(payoff_derivative _ _ _ hr hx).deriv]
  exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
    (base_pos x hx) (Real.exp_pos _).le) (sub_nonneg.mpr hs')

theorem payoff_late_max_slim (w r x : ℝ) (hw : 0 < w) (hr : 0 < r)
    (hr1 : r ≤ 1) (hdw : D r w ≤ 0) (hx : 0 ≤ x) :
    payoff r w x ≤ max (payoff r w 0) 0 := by
  have h0 : payoff r w w = 0 := by simp [payoff]
  by_cases hxw : x ≤ w
  · suffices H : payoff r w x ≤ max (payoff r w 0) (payoff r w w) by simpa only [h0] using H
    apply left_max (payoff r w) (fun u => logA r u-logA r w) hxw hx (by simp)
      (payoff_continuous r w).continuousOn
    · intro u hu
      exact (payoff_derivative _ _ _ hr hu.1).differentiableAt
    · intro u hu h
      exact payoff_sign_pos hr hw hu.1 h
    · intro u hu h
      exact payoff_sign_neg hr hw hu.1 h
    · intro u v z hu huv hvz hs hz
      exact logA_connected hr1 hu huv hvz hs hz
  · have hxa : w ≤ x := (le_of_not_ge hxw)
    have hAanti : AntitoneOn (logA r) (Ici w) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici w) ?_ ?_ ?_
      · intro u hu
        exact (logA_derivative r u (hw.trans_le hu)).continuousAt.continuousWithinAt
      · intro u hu
        exact (logA_derivative r u (hw.trans_le (interior_subset hu))).differentiableAt.differentiableWithinAt
      · intro u hu
        have hu' : w ≤ u := interior_subset hu
        rw [(logA_derivative r u (hw.trans_le hu')).deriv]
        exact ((D_strictAntiOn r hr1).antitoneOn hw (hw.trans_le hu') hu').trans hdw
    have hFanti : AntitoneOn (payoff r w) (Ici w) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici w) (payoff_continuous r w).continuousOn ?_ ?_
      · intro u hu
        exact (payoff_derivative _ _ _ hr (hw.trans_le (interior_subset hu))).differentiableAt.differentiableWithinAt
      · intro u hu
        have hu' : w ≤ u := interior_subset hu
        exact payoff_sign_neg hr hw (hw.trans_le hu')
          (sub_nonpos.mpr (hAanti (mem_Ici.mpr le_rfl) (mem_Ici.mpr hu') hu'))
    exact (hFanti (mem_Ici.mpr le_rfl) (mem_Ici.mpr hxa) hxa).trans (h0.le.trans (le_max_right _ _))

#print axioms payoff_late_max_slim
end PlatypusV2.M4CutoffShape

module

public import PlatypusV2.M4AnchorJoin
public import PlatypusV2.M4Envelope

@[expose] public section

/-! Proof development for the named mathematical module.




 -/
namespace PlatypusV2.M4CutoffShape
open Set M4Cutoff M4Envelope

private theorem strip_A_pos (r x : ℝ) (hx : 0 < x) : 0 < A r x := by
  unfold A
  rw [slope_closed _ hx]
  have hq : 0 < Real.exp (3*x)-1 := sub_pos.mpr (q_gt_one hx)
  positivity

private theorem strip_base_nonpos (x : ℝ) (hx : 0 < x) :
    1-3*Real.exp (3*x)/(Real.exp (3*x)+2) ≤ 0 := by
  have hq : 1 < Real.exp (3*x) := q_gt_one hx
  have hd : 0 < Real.exp (3*x)+2 := by positivity
  have h : 1 ≤ 3*Real.exp (3*x)/(Real.exp (3*x)+2) := by
    apply (le_div_iff₀ hd).2
    linarith
  linarith

private theorem strip_payoff_continuous (r w : ℝ) : Continuous (payoff r w) := by
  have hL : Continuous L := continuous_iff_continuousAt.2 fun x => (L_derivative x).continuousAt
  have hH : Continuous H := continuous_iff_continuousAt.2 fun x => (H_derivative x).continuousAt
  unfold payoff
  have he : Continuous (fun x => Real.exp (r*L x)) := Real.continuous_exp.comp (hL.const_mul r)
  exact ((continuous_const.mul (he.sub continuous_const)).add
    continuous_const).sub hH

private theorem strip_deriv_nonneg {r w x : ℝ} (hr : 0 < r) (hw : 0 < w) (hx : 0 < x)
    (hs : 0 ≤ logA r x-logA r w) : 0 ≤ deriv (payoff r w) x := by
  rw [logA_eq _ _ hx,logA_eq _ _ hw] at hs
  have hs' : A r w ≤ A r x := (Real.log_le_log_iff (strip_A_pos _ _ hw) (strip_A_pos _ _ hx)).mp
    (sub_nonneg.mp hs)
  rw [(payoff_derivative _ _ _ hr hx).deriv]
  exact mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonpos_of_nonneg
    (strip_base_nonpos x hx) (Real.exp_pos _).le) (sub_nonpos.mpr hs')

private theorem strip_deriv_nonpos {r w x : ℝ} (hr : 0 < r) (hw : 0 < w) (hx : 0 < x)
    (hs : logA r x-logA r w ≤ 0) : deriv (payoff r w) x ≤ 0 := by
  rw [logA_eq _ _ hx,logA_eq _ _ hw] at hs
  have hs' : A r x ≤ A r w := (Real.log_le_log_iff (strip_A_pos _ _ hx) (strip_A_pos _ _ hw)).mp
    (sub_nonpos.mp hs)
  rw [(payoff_derivative _ _ _ hr hx).deriv]
  exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
    (strip_base_nonpos x hx) (Real.exp_pos _).le) (sub_nonneg.mpr hs')

theorem payoff_left_endpoint_max (w r x : ℝ) (hw : 0 < w) (hr : 0 < r)
    (hr1 : r ≤ 1) (hx : 0 ≤ x) (hxw : x ≤ w) :
    payoff r w x ≤ max (payoff r w 0) 0 := by
  have h0 : payoff r w w = 0 := by simp [payoff]
  suffices H : payoff r w x ≤ max (payoff r w 0) (payoff r w w) by simpa only [h0] using H
  apply left_max (payoff r w) (fun u => logA r u-logA r w) hxw hx (by simp)
    (strip_payoff_continuous r w).continuousOn
  · intro u hu
    exact (payoff_derivative _ _ _ hr hu.1).differentiableAt
  · intro u hu h
    exact strip_deriv_nonneg hr hw hu.1 h
  · intro u hu h
    exact strip_deriv_nonpos hr hw hu.1 h
  · exact fun _ _ _ hu huv hvz hs hz => logA_connected hr1 hu huv hvz hs hz

private theorem strip_right_bound_from_guard {w r l h x : ℝ} (hw : 0 < w) (hr : 0 < r)
    (hr1 : r ≤ 1) (hl : 0 < l) (hlh : l ≤ h) (hhx : h ≤ x)
    (hAl : A r w ≤ A r l) (hAh : A r h < A r w) :
    payoff r w x ≤ payoff r w h := by
  have hp : 0 < h := hl.trans_le hlh
  have hsl : 0 ≤ logA r l-logA r w := by
    rw [logA_eq _ _ hl,logA_eq _ _ hw]
    exact sub_nonneg.mpr (Real.log_le_log (strip_A_pos _ _ hw) hAl)
  have hsh : logA r h-logA r w < 0 := by
    rw [logA_eq _ _ hp,logA_eq _ _ hw]
    exact sub_neg.mpr (Real.log_lt_log (strip_A_pos _ _ hp) hAh)
  apply right_guard (payoff r w) (fun y => logA r y-logA r w) hl hlh hhx
    hsl hsh (strip_payoff_continuous r w).continuousOn
  · intro u hu
    exact (payoff_derivative _ _ _ hr (hp.trans hu)).differentiableAt
  · intro u hu hs
    exact strip_deriv_nonpos hr hw (hp.trans hu) hs
  · exact fun _ _ _ hu huv hvz hs hz => logA_connected hr1 hu huv hvz hs hz

theorem payoff_right_strip {w r l h x B : ℝ} (hw : 0 < w) (hr : 0 < r)
    (hr1 : r ≤ 1) (hwl : w ≤ l) (hlh : l ≤ h) (hwx : w ≤ x)
    (hAl : A r w ≤ A r l) (hAh : A r h < A r w)
    (hBox : ∀ u ∈ Icc l h, payoff r w u ≤ B) :
    payoff r w x ≤ B := by
  by_cases hxH : h ≤ x
  · exact (strip_right_bound_from_guard hw hr hr1 (hw.trans_le hwl) hlh hxH hAl hAh).trans
      (hBox h ⟨hlh,le_rfl⟩)
  by_cases hxL : l ≤ x
  · exact hBox x ⟨hxL,le_of_not_ge hxH⟩
  · have hxl : x ≤ l := le_of_not_ge hxL
    have hl : 0 < l := hw.trans_le hwl
    have hs : 0 ≤ logA r l-logA r w := by
      rw [logA_eq _ _ hl,logA_eq _ _ hw]
      exact sub_nonneg.mpr (Real.log_le_log (strip_A_pos _ _ hw) hAl)
    have hm : MonotoneOn (payoff r w) (Icc w l) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) (strip_payoff_continuous r w).continuousOn ?_ ?_
      · intro y hy
        have hy' : y ∈ Icc w l := interior_subset hy
        exact (payoff_derivative _ _ _ hr (hw.trans_le hy'.1)).differentiableAt.differentiableWithinAt
      · intro y hy
        have hy' : y ∈ Icc w l := interior_subset hy
        exact strip_deriv_nonneg hr hw (hw.trans_le hy'.1)
          (logA_connected hr1 hw hy'.1 hy'.2 (by simp) hs)
    exact (hm ⟨hwx,hxl⟩ ⟨hwl,le_rfl⟩ hxl).trans (hBox l ⟨le_rfl,hlh⟩)

theorem payoff_transition_strip {w r l h x B : ℝ} (hw : 0 < w) (hr : 0 < r)
    (hr1 : r ≤ 1) (hlw : l ≤ w) (hwh : w ≤ h) (hx : 0 ≤ x)
    (hAh : A r h < A r w) (hB0 : payoff r w 0 ≤ B) (hB : 0 ≤ B)
    (hBox : ∀ u ∈ Icc l h, payoff r w u ≤ B) :
    payoff r w x ≤ B := by
  by_cases hxw : x ≤ w
  · exact (payoff_left_endpoint_max w r x hw hr hr1 hx hxw).trans (max_le hB0 hB)
  · exact payoff_right_strip hw hr hr1 le_rfl hwh (le_of_not_ge hxw) le_rfl hAh
      (fun u hu => hBox u ⟨hlw.trans hu.1,hu.2⟩)

#print axioms payoff_left_endpoint_max
#print axioms payoff_right_strip
#print axioms payoff_transition_strip
end PlatypusV2.M4CutoffShape

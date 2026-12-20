module

public import PlatypusV2.M4CutoffShape
public import PlatypusV2.M4CutoffVertical

@[expose] public section

namespace PlatypusV2.M4CutoffShape
open Set

theorem D_mono_r {r1 r2 x : ℝ} (hx : 0 < x) (hr : r1 ≤ r2) :
    D r1 x ≤ D r2 x := by
  have hq := q_gt_one hx
  have hqp : 0 < q x+2 := by linarith
  have h : 1 ≤ (3*q x)/(q x+2) := by
    apply (le_div_iff₀ hqp).2
    linarith
  have hm := mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr h)
  have hi : D r2 x-D r1 x = (r2-r1)*(3*q x/(q x+2)-1) := by
    unfold D
    ring
  linarith

theorem D_time_anti (a : ℝ) (ha : 0 < a) :
    AntitoneOn (fun t : ℝ => D (1-t) (a/(1-t))) (Ico 0 1) := by
  intro t₀ ht₀ t₁ ht₁ h
  have r₀ : 0 < 1-t₀ := sub_pos.mpr ht₀.2
  have r₁ : 0 < 1-t₁ := sub_pos.mpr ht₁.2
  have hR : 1-t₁ ≤ 1-t₀ := by linarith
  have hw : a/(1-t₀) ≤ a/(1-t₁) := div_le_div_of_nonneg_left ha.le r₁ hR
  have hwp : 0 < a/(1-t₀) := div_pos ha r₀
  have hwp' : 0 < a/(1-t₁) := div_pos ha r₁
  exact ((D_strictAntiOn _ (by linarith [ht₁.1])).antitoneOn hwp hwp' hw).trans (D_mono_r hwp hR)
theorem slope_closed (x : ℝ) (hx : 0 < x) :
    M4Cutoff.beadSlope x = 9*x*Real.exp (2*x)/(Real.exp (3*x)-1) := by
  let e := Real.exp (3*x)
  have epos : 0 < e := Real.exp_pos _
  have egt : 1 < e := q_gt_one hx
  have h₂ : Real.exp (2*x) = Real.exp (-x)*e := by
    rw [show 2*x = -x+3*x by ring, Real.exp_add]
  have hneg : Real.exp (-3*x) = 1/e := by
    rw [show -3*x = -(3*x) by ring, Real.exp_neg, one_div]
  have hn : 1-1/e ≠ 0 := by
    have : 1/e < 1 := by rwa [div_lt_iff₀ epos, one_mul]
    linarith
  rw [M4Cutoff.beadSlope,M4Cutoff.damp,h₂,hneg]
  change 9*(x*Real.exp (-x))/(1-1/e) = 9*x*(Real.exp (-x)*e)/(e-1)
  field_simp [epos.ne',egt.ne',hn]

noncomputable def logA (r x : ℝ) := Real.log 9 + Real.log x+2*x-
  Real.log (q x-1)+(1-r)*M4Cutoff.L x

theorem logA_derivative (r x : ℝ) (hx : 0 < x) :
    HasDerivAt (logA r) (D r x) x := by
  have hq : HasDerivAt q (q x*3) x := by
    exact ((hasDerivAt_id x).const_mul 3).exp.congr_deriv (by simp [q])
  have hL := M4Cutoff.L_derivative x
  have hlog := ((hasDerivAt_id x).log hx.ne').const_add (Real.log 9)
  have h2 := (hasDerivAt_id x).const_mul 2
  have hqlog := (hq.sub_const 1).log ((sub_pos.mpr (q_gt_one hx)).ne')
  have hh := (((hlog.add h2).sub hqlog).add (hL.const_mul (1-r)))
  change HasDerivAt (logA r) _ x at hh
  refine hh.congr_deriv ?_
  unfold D q
  simp only [id_eq,div_eq_mul_inv,one_mul,mul_one]
  ring

theorem logA_eq (r x : ℝ) (hx : 0 < x) :
    logA r x = Real.log (M4Cutoff.A r x) := by
  have hq : 0 < Real.exp (3*x)-1 := sub_pos.mpr (q_gt_one hx)
  unfold logA M4Cutoff.A
  rw [slope_closed _ hx,Real.log_mul ((div_pos (by positivity : 0 < 9*x*Real.exp (2*x)) hq).ne')
    (Real.exp_pos _).ne',Real.log_div (by positivity) hq.ne',
    Real.log_mul (by positivity) (Real.exp_pos _).ne',
    Real.log_mul (by norm_num : (9:ℝ) ≠ 0) hx.ne']
  simp only [Real.log_exp]
  rfl

theorem logA_connected {r w u v z : ℝ} (hr : r ≤ 1) (hu : 0 < u)
    (huv : u ≤ v) (hvz : v ≤ z)
    (hul : 0 ≤ logA r u-logA r w) (hzl : 0 ≤ logA r z-logA r w) :
    0 ≤ logA r v-logA r w := by
  rcases huv.eq_or_lt with h|h₀
  · rwa [← h]
  rcases hvz.eq_or_lt with h|h₁
  · rwa [h]
  by_contra! hs
  have hleft : ContinuousOn (logA r) (Icc u v) :=
    fun x hx => (logA_derivative r x (hu.trans_le hx.1)).continuousAt.continuousWithinAt
  have hright : ContinuousOn (logA r) (Icc v z) :=
    fun x hx =>
      (logA_derivative r x (hu.trans_le (huv.trans hx.1))).continuousAt.continuousWithinAt
  obtain ⟨p,hp,eqp⟩ := exists_deriv_eq_slope (f := logA r) h₀ hleft
    (fun x hx => (logA_derivative r x (hu.trans hx.1)).differentiableAt.differentiableWithinAt)
  obtain ⟨q0,hq,eqq⟩ := exists_deriv_eq_slope (f := logA r) h₁ hright
    (fun x hx => (logA_derivative r x (hu.trans (h₀.trans hx.1))).differentiableAt.differentiableWithinAt)
  rw [(logA_derivative r p (hu.trans hp.1)).deriv] at eqp
  rw [(logA_derivative r q0 (hu.trans (h₀.trans hq.1))).deriv] at eqq
  have hd1 : D r p < 0 := by
    rw [eqp]
    exact div_neg_of_neg_of_pos (by linarith) (sub_pos.mpr h₀)
  have hd2 : 0 < D r q0 := by
    rw [eqq]
    exact div_pos (by linarith) (sub_pos.mpr h₁)
  have hm := (D_strictAntiOn r hr)
    (show p ∈ Ioi 0 from hu.trans hp.1)
    (show q0 ∈ Ioi 0 from hu.trans (h₀.trans hq.1)) (hp.2.trans hq.1)
  linarith

#print axioms D_time_anti
#print axioms logA_connected
end PlatypusV2.M4CutoffShape

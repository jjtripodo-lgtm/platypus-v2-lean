module
public import PlatypusV2.M4ExplicitClock

@[expose] public section

namespace PlatypusV2.M4ExplicitClock
open Filter Set M4Cutoff
open scoped Topology

theorem vanishingExp (a : ℝ) (ha : 0 < a) :
    Tendsto (fun t : ℝ => Real.exp (-3*y a t)) (𝓝[<] (1:ℝ)) (𝓝 0) := by
  have hr : Tendsto (fun t : ℝ => 1-t) (𝓝[<] (1:ℝ)) (𝓝[>] (0:ℝ)) := by
    refine tendsto_inf.2 ⟨?_,?_⟩
    · have hc : Continuous (fun t : ℝ => 1-t) := continuous_const.sub continuous_id
      simpa using show Tendsto (fun t : ℝ => 1-t) (𝓝[<] (1:ℝ)) (𝓝 (1-(1:ℝ))) from (hc.continuousAt (x := (1:ℝ))).continuousWithinAt (s := Iio 1)
    · exact tendsto_principal.mpr (mem_of_superset self_mem_nhdsWithin fun x (hx : x < 1) => (show 0 < 1-x from sub_pos.mpr hx))
  have hy : Tendsto (y a) (𝓝[<] (1:ℝ)) atTop := by
    unfold y
    simpa only [div_eq_mul_inv,Function.comp_def] using
      ((tendsto_inv_nhdsGT_zero.comp hr).const_mul_atTop ha)
  exact Real.tendsto_exp_atBot.comp (hy.const_mul_atTop_of_neg (show (-3:ℝ) < 0 by norm_num))

theorem bRight (a : ℝ) (ha : 0 < a) :
    Tendsto (b a) (𝓝[<] (1:ℝ)) (𝓝 2) := by
  have h := vanishingExp a ha
  have hh := ((h.const_sub 1).const_mul 2).div ((h.const_mul 2).const_add 1)
    (by norm_num : 1 + 2*(0:ℝ) ≠ 0)
  simp only [mul_zero,sub_zero,mul_one,add_zero,div_one] at hh
  refine hh.congr' (Eventually.of_forall fun t => ?_)
  have hp : 0 < q a t := Real.exp_pos _
  have he : Real.exp (-3*y a t) = (q a t)⁻¹ := by
    rw [show -3*y a t = -(3*y a t) by ring, Real.exp_neg]
    rfl
  change 2*(1-Real.exp (-3*y a t))/(1+2*Real.exp (-3*y a t)) = _
  rw [he,b]
  field_simp [hp.ne',show q a t+2 ≠ 0 by linarith,
    show 1+2*(q a t)⁻¹ ≠ 0 by positivity]

theorem lRight (a : ℝ) (ha : 0 < a) :
    Tendsto (l a) (𝓝[<] (1:ℝ)) (𝓝 (Real.exp (2*a))) := by
  have hv := (vanishingExp a ha).const_mul 2 |>.const_add 1
  have hv0 : Tendsto (fun t : ℝ => 1+2*Real.exp (-3*y a t)) (𝓝[<] (1:ℝ)) (𝓝 1) := by
    simpa using hv
  have hh : Tendsto (fun t : ℝ => 1-t) (𝓝[<] (1:ℝ)) (𝓝 0) := by
    have hc : Continuous (fun t : ℝ => 1-t) := continuous_const.sub continuous_id
    simpa using show Tendsto (fun t : ℝ => 1-t) (𝓝[<] (1:ℝ)) (𝓝 (1-(1:ℝ))) from (hc.continuousAt (x := (1:ℝ))).continuousWithinAt (s := Iio 1)
  have hh' := (Real.continuous_exp.continuousAt.tendsto.comp ((hh.mul (hv0.log (by norm_num))).const_add (2*a)))
  simp only [Real.log_one,mul_zero,add_zero] at hh'
  refine hh'.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : t < 1)
  change Real.exp (2*a+(1-t)*Real.log (1+2*Real.exp (-3*y a t))) = l a t
  rw [l,M4ActualGrid.L_alt]
  congr 1
  unfold y
  field_simp [show 1-t ≠ 0 by linarith]
  ring

theorem plastic_endpoints {s : ℝ} (hs : 1 < s) (he : s^3=s^2+1) :
    let a := Real.log s
    Tendsto (w a) (𝓝[>] (0:ℝ)) (𝓝 0) ∧
    Tendsto (w a) (𝓝[<] (1:ℝ)) (𝓝 3) ∧
    Tendsto (phi a) (𝓝[>] (0:ℝ)) (𝓝 ((s^2+3)/s)) ∧
    Tendsto (phi a) (𝓝[<] (1:ℝ)) (𝓝 (s^2+3)) := by
  dsimp only
  let a := Real.log s
  have hs0 : 0 < s := by linarith
  have ha : 0 < a := Real.log_pos hs
  have h2 : Real.exp (2*a) = s^2 := by
    rw [show 2*a = a+a by ring, Real.exp_add, show Real.exp a = s from Real.exp_log hs0]
    ring
  have h3 : q a 0 = s^3 := by
    rw [q,show y a 0 = a by simp [y],show 3*a = a+a+a by ring,
      Real.exp_add,Real.exp_add,show Real.exp a = s from Real.exp_log hs0]
    ring
  have hb : b a 0 = 2*s^2/(s^2+3) := by rw [b,h3,he]; ring_nf
  have hb0 : b a 0 ≠ 0 := by rw [hb]; positivity
  have hl : l a 0 = (s^2+3)/s := by
    rw [l,show -(1-(0:ℝ)) = -1 by norm_num,neg_one_mul,L,
      show Real.exp (3*y a 0) = s^3 from h3,show y a 0 = a by simp [y]]
    rw [neg_sub,Real.exp_sub,Real.exp_log (show 0 < s^3+2 by positivity),
      show Real.exp a = s from Real.exp_log hs0,he]
    ring
  have hp : phi a 0 = (s^2+3)/s := by
    rw [phi,mul_div_cancel_right₀ _ hb0,hl]
  have hy : ContinuousAt (y a) 0 := by
    exact continuousAt_const.div ((continuous_const.sub continuous_id).continuousAt) (by norm_num)
  have hq : ContinuousAt (q a) 0 := Real.continuous_exp.continuousAt.comp (continuousAt_const.mul hy)
  have hL : ContinuousAt (fun t => L (y a t)) 0 := by
    apply hy.sub
    apply ((hq.add continuousAt_const)).log
    change q a 0+2 ≠ 0
    rw [h3]
    positivity
  have hℓ : ContinuousAt (l a) 0 :=
    Real.continuous_exp.continuousAt.comp (((continuous_const.sub continuous_id).continuousAt.neg).mul hL)
  have hB : ContinuousAt (b a) 0 := by
    apply (continuousAt_const.mul (hq.sub continuousAt_const)).div (hq.add continuousAt_const)
    change q a 0+2 ≠ 0
    rw [h3]
    positivity
  have hΦ : ContinuousAt (phi a) 0 :=
    (hℓ.mul hB).div continuousAt_const hb0
  have hwl : Tendsto (w a) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have hh := (hΦ.sub hℓ).continuousWithinAt (s := Ioi 0)
    change Tendsto (w a) (𝓝[>] (0:ℝ)) (𝓝 (phi a 0-l a 0)) at hh
    simpa only [hp,hl,sub_self] using hh
  have hφl : Tendsto (phi a) (𝓝[>] (0:ℝ)) (𝓝 ((s^2+3)/s)) := by
    have hh := hΦ.continuousWithinAt (s := Ioi 0)
    change Tendsto (phi a) (𝓝[>] (0:ℝ)) (𝓝 (phi a 0)) at hh
    rwa [hp] at hh
  have hφr : Tendsto (phi a) (𝓝[<] (1:ℝ)) (𝓝 (s^2+3)) := by
    have hh := ((lRight a ha).mul (bRight a ha)).div tendsto_const_nhds hb0
    change Tendsto (phi a) (𝓝[<] (1:ℝ)) (𝓝 (Real.exp (2*a)*2/b a 0)) at hh
    rw [h2,hb,show s^2*2/(2*s^2/(s^2+3))=s^2+3 by
      field_simp [hs0.ne',show s^2+3 ≠ 0 by positivity]] at hh
    exact hh
  have hwr := hφr.sub (lRight a ha)
  rw [h2,show s^2+3-s^2=3 by ring] at hwr
  exact ⟨hwl,hwr,hφl,hφr⟩

#print axioms plastic_endpoints
end PlatypusV2.M4ExplicitClock

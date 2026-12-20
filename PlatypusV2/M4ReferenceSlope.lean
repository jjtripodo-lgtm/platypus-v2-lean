module
public import PlatypusV2.M4QutritProfile
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace PlatypusV2.M4ReferenceSlope
open Set PlatypusV2.M4QutritProfile
noncomputable def tCoord (t : ℝ) : ℝ := t^3/(t^3+2)
noncomputable def beadScaled (t : ℝ) : ℝ := 3*t/(t^3+2)
noncomputable def profile (u : ℝ) : ℝ := fQ (u/3)

theorem ratio_le (t : ℝ) (ht : 1 ≤ t) : 3*t^2*Real.log t ≤ 2*(t^3-1) := by
  let g := fun t : ℝ => 2*(t-t⁻¹^2)-3*Real.log t
  have hD (x : ℝ) (hx0 : 0 < x) : HasDerivAt g ((2*x^3-3*x^2+4)/x^3) x := by
    have hd1 := (((hasDerivAt_id x).sub (((hasDerivAt_id x).inv hx0.ne').pow 2)).const_mul 2).sub
      ((Real.hasDerivAt_log hx0.ne').const_mul 3)
    convert hd1 using 1
    · funext y; rfl
    · dsimp
      field_simp
      ring
  have hg : MonotoneOn g (Ici 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    · have hc : ContinuousOn (fun t : ℝ => t⁻¹) (Ici 1) :=
        continuousOn_id.inv₀ (fun x hx => ne_of_gt (lt_of_lt_of_le zero_lt_one hx))
      have hl : ContinuousOn Real.log (Ici 1) :=
        Real.continuousOn_log.mono (fun x hx => ne_of_gt (lt_of_lt_of_le zero_lt_one hx))
      exact (continuousOn_const.mul (continuousOn_id.sub (hc.pow 2))).sub (continuousOn_const.mul hl)
    · intro x hx
      rw [interior_Ici] at hx
      exact (hD x (by linarith [show 1 < x from hx])).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      have hx0 : 0 < x := by linarith [show 1 < x from hx]
      rw [(hD x hx0).deriv]
      apply div_nonneg
      · have h1 : 0 ≤ (x-1)^2*(2*x+1) := by positivity
        nlinarith
      · positivity
  have h := hg (show (1:ℝ) ∈ Ici 1 by simp) ht ht
  have h' : 0 ≤ 2*(t-t⁻¹^2)-3*Real.log t := by simpa [g] using h
  have ht0 : 0 < t := by linarith
  have hh := mul_nonneg h' (show 0 ≤ t^2 by positivity)
  field_simp at hh
  nlinarith

theorem scaled_profile_agrees {t : ℝ} (ht : 1 ≤ t) :
    profile (beadScaled t) = ternaryEntropy (tCoord t) := by
  have ht0 : 0 < t := by linarith
  have hd : 0 < t^3+2 := by positivity
  have hx : tCoord t ∈ Icc (1/3:ℝ) 1 := by
    refine ⟨(le_div_iff₀ hd).2 ?_,(div_le_iff₀ hd).2 (by linarith)⟩
    nlinarith [pow_le_pow_left₀ (show (0:ℝ)≤1 by norm_num) ht 3]
  have hu : beadScaled t / 3 ∈ Icc (0:ℝ) (1/3) := by
    refine ⟨by unfold beadScaled; positivity,?_⟩
    unfold beadScaled
    have hh := mul_nonneg (sq_nonneg (t-1)) (show 0 ≤ t+2 by linarith)
    apply (div_le_iff₀ (by norm_num : (0:ℝ)<3)).2
    apply (div_le_iff₀ hd).2
    nlinarith
  apply fQ_physical_profile hu hx
  unfold cubeBead tCoord beadScaled
  field_simp
  ring

theorem tCoord_strictMono : StrictMonoOn tCoord (Ici 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici _)
  · exact (continuous_id.pow 3).continuousOn.div
      (((continuous_id.pow 3).add continuous_const).continuousOn)
      (fun x hx => by
        have h : 0 < x := by linarith [show 1≤x from hx]
        positivity)
  · intro x hx
    rw [interior_Ici] at hx
    have hx0 : 0 < x := by linarith [show 1<x from hx]
    have hd : 0 < x^3+2 := by positivity
    have hd1 := ((hasDerivAt_id x).pow 3).div
      (((hasDerivAt_id x).pow 3).add_const 2) hd.ne'
    have hh : HasDerivAt tCoord (6*x^2/(x^3+2)^2) x := by
      convert hd1 using 1
      · funext y; rfl
      · dsimp
        field_simp
        ring
    rw [hh.deriv]
    positivity

theorem profile_param_monotone : MonotoneOn
    (fun t => ternaryEntropy (tCoord t) - 2*beadScaled t) (Ici 1) := by
  have htc : ContinuousOn tCoord (Ici 1) := by
    unfold tCoord
    exact (continuous_id.pow 3).continuousOn.div
      (((continuous_id.pow 3).add continuous_const).continuousOn)
      (fun x hx => by
        have h : 0 < x := by linarith [show 1≤x from hx]
        positivity)
  have hbc : ContinuousOn beadScaled (Ici 1) := by
    unfold beadScaled
    exact (continuous_const.mul continuous_id).continuousOn.div
      (((continuous_id.pow 3).add continuous_const).continuousOn)
      (fun x hx => by
        have h : 0 < x := by linarith [show 1≤x from hx]
        positivity)
  have hec : Continuous ternaryEntropy := (Real.binEntropy_continuous.add
      ((continuous_const.sub continuous_id).mul continuous_const))
  have hDeriv (t : ℝ) (ht1 : 1 < t) : HasDerivAt
      (fun t => ternaryEntropy (tCoord t) - 2*beadScaled t)
      ((-3*Real.log t)*(6*t^2/(t^3+2)^2)-2*(6*(1-t^3)/(t^3+2)^2)) t := by
    have ht0 : 0 < t := by linarith
    have hden : 0 < t^3+2 := by positivity
    have ha : HasDerivAt tCoord (6*t^2/(t^3+2)^2) t := by
      convert ((hasDerivAt_id t).pow 3).div
        (((hasDerivAt_id t).pow 3).add_const 2) hden.ne' using 1
      · funext y; rfl
      · dsimp; field_simp; ring
    have hb : HasDerivAt beadScaled (6*(1-t^3)/(t^3+2)^2) t := by
      convert ((hasDerivAt_id t).const_mul 3).div
        (((hasDerivAt_id t).pow 3).add_const 2) hden.ne' using 1
      · funext y; rfl
      · dsimp; field_simp; ring
    have hx : 0 < tCoord t := by unfold tCoord; positivity
    have hx1 : tCoord t < 1 := (div_lt_one hden).2 (by linarith)
    have hd₀ := (Real.hasDerivAt_binEntropy hx.ne' hx1.ne).add
      (((hasDerivAt_const (tCoord t) (1:ℝ)).sub (hasDerivAt_id (tCoord t))).mul_const (Real.log 2))
    have hd₁ : HasDerivAt ternaryEntropy (Real.log (1-tCoord t)-Real.log (tCoord t)-Real.log 2)
        (tCoord t) := by
      convert hd₀ using 1
      · funext y; rfl
      · ring
    have hLog : Real.log (1-tCoord t)-Real.log (tCoord t)-Real.log 2 = -3*Real.log t := by
      have he : 1-tCoord t = 2/(t^3+2) := by unfold tCoord; field_simp; ring
      rw [he]
      nth_rw 1 [tCoord]
      rw [Real.log_div (by norm_num) hden.ne',Real.log_div (by positivity) hden.ne',Real.log_pow]
      ring
    rw [hLog] at hd₁
    exact (hd₁.comp t ha).sub (hb.const_mul 2)
  apply monotoneOn_of_deriv_nonneg (convex_Ici _)
  · exact (hec.comp_continuousOn htc).sub (continuousOn_const.mul hbc)
  · intro t ht
    rw [interior_Ici] at ht
    exact (hDeriv t ht).differentiableAt.differentiableWithinAt
  · intro t ht
    rw [interior_Ici] at ht
    rw [(hDeriv t ht).deriv]
    have h := ratio_le t (show 1 < t from ht).le
    have hden : 0 < t^3+2 := by
      have : 0 < t := by linarith [show 1<t from ht]
      positivity
    field_simp
    nlinarith

theorem positive_profile_parameter {u : ℝ} (hu : u ∈ Ioc (0:ℝ) 1) :
    ∃ t ≥ 1, tCoord t = qutritCoord (u/3) ∧ beadScaled t = u := by
  let x := qutritCoord (u/3)
  have hx : x ∈ Icc (1/3:ℝ) 1 := qutritCoord_range _
  have hcube : cubeBead x = (u/3)^3 := by
    rw [show x = qutritCoord (u/3) by rfl,qutritCoord_eq]
    unfold clampCube
    have hhi : u/3 ≤ (1/3:ℝ) := by linarith [hu.2]
    have hlo : 0 ≤ u/3 := by linarith [hu.1]
    rw [min_eq_right (by nlinarith [pow_le_pow_left₀ hlo hhi 3]),max_eq_right (pow_nonneg hlo _)]
  have hx1 : x < 1 := by
    by_contra! hbad
    have he : x = 1 := le_antisymm hx.2 hbad
    rw [he] at hcube
    norm_num [cubeBead] at hcube
    exact (ne_of_gt (pow_pos (by linarith [hu.1] : 0<u/3) 3)) hcube.symm
  have hx0 : 0 < x := by linarith [hx.1]
  have hx' : 0 < 1-x := by linarith
  have hbase : 1 ≤ 2*x/(1-x) := (le_div_iff₀ hx').2 (by linarith [hx.1])
  let t := (2*x/(1-x)) ^ (1/3 : ℝ)
  have ht : 1 ≤ t := Real.one_le_rpow hbase (by norm_num)
  have ht0 : 0 < t := by linarith
  have htc : t^3 = 2*x/(1-x) := by
    simpa only [t,one_div,Nat.cast_ofNat] using Real.rpow_inv_natCast_pow
      (show 0 ≤ 2*x/(1-x) by positivity) (show (3:ℕ) ≠ 0 by decide)
  have hd : 0 < t^3+2 := by positivity
  have he : tCoord t = x := by
    unfold tCoord
    rw [htc]
    field_simp
    ring
  refine ⟨t,ht,he,?_⟩
  have hh : (beadScaled t / 3)^3 = (u/3)^3 := by
    rw [← hcube,← he]
    unfold cubeBead tCoord beadScaled
    field_simp
    ring
  have h := (pow_left_inj₀ (show 0 ≤ beadScaled t / 3 by unfold beadScaled; positivity)
    (show 0 ≤ u/3 by linarith [hu.1]) (by decide : (3:ℕ) ≠ 0)).mp hh
  linarith

theorem profile_two_lipschitz_positive {u w : ℝ} (hu : u ∈ Ioc (0:ℝ) 1)
    (hw : w ∈ Ioc (0:ℝ) 1) (huw : u ≤ w) :
    profile w - profile u ≤ 2*(w-u) := by
  obtain ⟨s,hs,hsx,hsu⟩ := positive_profile_parameter hu
  obtain ⟨t,ht,htx,htw⟩ := positive_profile_parameter hw
  have hx : qutritCoord (w/3) ≤ qutritCoord (u/3) := by
    apply (cubeBead_strictAnti.le_iff_ge (qutritCoord_range _) (qutritCoord_range _)).mp
    rw [qutritCoord_eq,qutritCoord_eq]
    unfold clampCube
    exact max_le_max_left _ (min_le_min_left _
      (pow_le_pow_left₀ (by linarith [hu.1]) (by linarith) 3))
  have hts : t ≤ s := (tCoord_strictMono.le_iff_le ht hs).mp (by rwa [hsx,htx])
  have hh := profile_param_monotone ht hs hts
  dsimp only at hh
  have h₀ := scaled_profile_agrees hs
  have h₁ := scaled_profile_agrees ht
  rw [hsu,htw] at hh
  rw [hsu] at h₀
  rw [htw] at h₁
  linarith

#print axioms profile_two_lipschitz_positive
#print axioms profile_param_monotone
end PlatypusV2.M4ReferenceSlope

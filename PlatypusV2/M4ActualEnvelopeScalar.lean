module

public import PlatypusV2.M4ActualGridFtIdentity
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

@[expose] public section

/-! Proof development for the named mathematical module.

 -/
namespace PlatypusV2.M4LiteralIntegralActualEnvelope
open Set
open scoped Interval
open M4ActualGrid

noncomputable def actualEnvelope (a t : ℝ) : ℝ :=
  sSup ((fun z => F.real t z a) '' Ici (0:ℝ))

noncomputable def offset (a t : ℝ) : ℝ :=
  M4Cutoff.H (a/(1-t)) -
    coeff a t * Real.exp ((1-t)*M4Cutoff.L (a/(1-t)))

noncomputable def varying (a : ℝ) (p : ℝ × ℝ) : ℝ :=
  coeff a p.1 * p.2^(1-p.1) + offset a p.1

theorem payoff_separation {a t z : ℝ} (ha : 0 < a) (ht : t < 1) :
    F.real t z a = varying a (t,Real.exp (M4Cutoff.L z)) - M4Cutoff.H z := by
  rw [F_real_eq _ _ _ (div_pos ha (sub_pos.mpr ht))]
  unfold M4Cutoff.payoff varying offset coeff
  simp only
  rw [mul_comm (1-t) (M4Cutoff.L z), Real.exp_mul]
  ring

theorem vertical_exp_mem {z : ℝ} (hz : 0 ≤ z) :
    Real.exp (M4Cutoff.L z) ∈ Icc (0:ℝ) 1 := by
  refine ⟨(Real.exp_pos _).le,?_⟩
  rw [← Real.exp_zero, Real.exp_le_exp, L_alt]
  have hlog : 0 ≤ Real.log (1+2*Real.exp (-3*z)) :=
    Real.log_nonneg (by have := Real.exp_pos (-3*z); linarith)
  linarith

theorem bead_entropy_nonneg {z : ℝ} (hz : 0 ≤ z) : 0 ≤ M4Cutoff.H z := by
  rw [H_alt]
  exact add_nonneg (Real.log_nonneg (by have := Real.exp_pos (-3*z); linarith))
    (div_nonneg (by positivity) (by positivity))

set_option maxHeartbeats 600000 in
theorem varying_continuousOn {a T : ℝ} (ha : 0 < a) (hT : T < 1) :
    ContinuousOn (varying a) (Icc 0 T ×ˢ Icc 0 1) := by
  intro p hp
  have ht : p.1 < 1 := hp.1.2.trans_lt hT
  have hc : ContinuousAt (coeff a) p.1 := (coeff_derivative a p.1 ha ht).continuousAt
  have hw : ContinuousAt (fun t : ℝ => a/(1-t)) p.1 :=
    continuousAt_const.div (continuousAt_const.sub continuousAt_id) (sub_pos.mpr ht).ne'
  have hL : ContinuousAt (fun q : ℝ => M4Cutoff.L (a/(1-q))) p.1 := (M4Cutoff.L_derivative (a/(1-p.1))).continuousAt.comp' (f := fun q : ℝ => a/(1-q)) hw
  have hH : ContinuousAt (fun q : ℝ => M4Cutoff.H (a/(1-q))) p.1 := (M4Cutoff.H_derivative (a/(1-p.1))).continuousAt.comp' (f := fun q : ℝ => a/(1-q)) hw
  have hr : ContinuousAt (fun t : ℝ => 1-t) p.1 := continuousAt_const.sub continuousAt_id
  have hmul := hr.mul hL
  have hexp : ContinuousAt (fun t : ℝ => Real.exp ((1-t) * M4Cutoff.L (a/(1-t)))) p.1 := Real.continuous_exp.continuousAt.comp' (f := fun t : ℝ => (1-t)*M4Cutoff.L (a/(1-t))) hmul
  have ho : ContinuousAt (offset a) p.1 := hH.sub (hc.mul hexp)
  have hpow : ContinuousAt (fun q : ℝ × ℝ => q.2^(1-q.1)) p :=
    continuousAt_snd.rpow (continuousAt_const.sub continuousAt_fst)
      (.inr (sub_pos.mpr ht))
  exact (((hc.comp continuousAt_fst).mul hpow).add
    (ho.comp continuousAt_fst)).continuousWithinAt

theorem actual_values_nonempty (a t : ℝ) :
    ((fun z => F.real t z a) '' Ici (0:ℝ)).Nonempty :=
  ⟨_,⟨0,Set.mem_Ici.mpr (le_refl (0:ℝ)),rfl⟩⟩

theorem actual_values_bdd {a t : ℝ} (ha : 0 < a) (ht : t < 1) :
    BddAbove ((fun z => F.real t z a) '' Ici (0:ℝ)) := by
  refine ⟨max 0 (coeff a t)+offset a t,?_⟩
  rintro _ ⟨z,hz,rfl⟩
  change F.real t z a ≤ _
  rw [payoff_separation ha ht,varying]
  have hy := vertical_exp_mem hz
  have hp0 : 0 ≤ (Real.exp (M4Cutoff.L z))^(1-t) := Real.rpow_nonneg hy.1 _
  have hp1 : (Real.exp (M4Cutoff.L z))^(1-t) ≤ 1 :=
    Real.rpow_le_one hy.1 hy.2 (sub_pos.mpr ht).le
  have hmul : coeff a t * (Real.exp (M4Cutoff.L z))^(1-t) ≤ max 0 (coeff a t) := by
    calc
      _ ≤ max 0 (coeff a t) * (Real.exp (M4Cutoff.L z))^(1-t) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) hp0
      _ ≤ max 0 (coeff a t)*1 := mul_le_mul_of_nonneg_left hp1 (le_max_left _ _)
      _ = _ := mul_one _
  linarith only [hmul,bead_entropy_nonneg hz]

theorem actualEnvelope_nonneg {a t : ℝ} (ha : 0 < a) (ht : t < 1) :
    0 ≤ actualEnvelope a t := by
  let z := a/(1-t)
  have hz : 0 < z := div_pos ha (sub_pos.mpr ht)
  have h0 : F.real t z a = 0 := by
    rw [F_real_eq _ _ _ hz]
    change M4Cutoff.payoff (1-t) z z = 0
    simp [M4Cutoff.payoff]
  unfold actualEnvelope
  have hm : F.real t z a ∈ ((fun w => F.real t w a) '' Ici (0:ℝ)) := ⟨z,Set.mem_Ici.mpr hz.le,rfl⟩
  have hle := le_csSup (actual_values_bdd ha ht) hm
  simpa only [h0] using hle

/-- Uniform front-prefix control of the true supremum. The profile H(z)
cancels before comparing times, so no inverse L or attainment at z=∞
is needed. -/
theorem actualEnvelope_continuousOn {a T : ℝ} (ha : 0 < a) (hT : T < 1) :
    ContinuousOn (actualEnvelope a) (Icc 0 T) := by
  apply UniformContinuousOn.continuousOn
  rw [Metric.uniformContinuousOn_iff]
  intro ε hε
  have hp := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous
    (varying_continuousOn ha hT)
  obtain ⟨d,hd,hdist⟩ := Metric.uniformContinuousOn_iff.mp hp (ε/2) (by positivity)
  refine ⟨d,hd,?_⟩
  intro t ht u hu htu
  have hclose (x y : ℝ) (hx : x ∈ Icc 0 T) (hy : y ∈ Icc 0 T)
      (hxy : dist x y < d) :
      actualEnvelope a x ≤ actualEnvelope a y+ε/2 := by
    unfold actualEnvelope
    apply csSup_le (actual_values_nonempty a x)
    rintro _ ⟨z,hz,rfl⟩
    let r := Real.exp (M4Cutoff.L z)
    have hr : r ∈ Icc (0:ℝ) 1 := vertical_exp_mem hz
    have hg := hdist (x,r) ⟨hx,hr⟩ (y,r) ⟨hy,hr⟩
      (by simpa [Prod.dist_eq, max_eq_left dist_nonneg] using hxy)
    rw [Real.dist_eq,abs_lt] at hg
    have hxF := payoff_separation (z:=z) ha (hx.2.trans_lt hT)
    have hyF := payoff_separation (z:=z) ha (hy.2.trans_lt hT)
    have hb := le_csSup (actual_values_bdd ha (hy.2.trans_lt hT))
      (show F.real y z a ∈ ((fun w => F.real y w a) '' Ici (0:ℝ)) from ⟨z,hz,rfl⟩)
    have hg' := hg.2
    change varying a (x,r) - varying a (y,r) < ε/2 at hg'
    change F.real x z a = varying a (x,r) - M4Cutoff.H z at hxF
    change F.real y z a = varying a (y,r) - M4Cutoff.H z at hyF
    linarith only [hg',hxF,hyF,hb]
  rw [Real.dist_eq,abs_lt]
  have hx := hclose t u ht hu htu
  have hy := hclose u t hu ht (by simpa [dist_comm] using htu)
  exact ⟨by linarith only [hy,hε],by linarith only [hx,hε]⟩


#print axioms actualEnvelope_continuousOn
end PlatypusV2.M4LiteralIntegralActualEnvelope

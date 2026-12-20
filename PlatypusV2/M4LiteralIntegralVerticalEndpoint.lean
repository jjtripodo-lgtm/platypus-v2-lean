module
public import PlatypusV2.M4ActualEnvelopeScalar
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Proof development for the named mathematical module.
 -/
@[expose] public section
namespace PlatypusV2.M4LiteralIntegralVerticalEndpoint
open Filter Set M4ActualGrid M4LiteralIntegralActualEnvelope
open scoped Topology

theorem decay {b : ℝ} (hb : 0 < b) :
    Tendsto (fun z : ℝ => Real.exp (-b*z)) atTop (𝓝 0) := by
  have hm : Tendsto (fun z : ℝ => b*z) atTop atTop := tendsto_id.const_mul_atTop hb
  have hc := Real.tendsto_exp_neg_atTop_nhds_zero.comp hm
  change Tendsto (fun z : ℝ => Real.exp (-(b*z))) atTop (𝓝 0) at hc
  simpa only [neg_mul] using hc

theorem vertical_coordinate_formula (z : ℝ) :
    Real.exp (M4Cutoff.L z) = Real.exp (-2*z)/(1+2*Real.exp (-3*z)) := by
  rw [L_alt,Real.exp_sub,Real.exp_log (by positivity)]

theorem vertical_coordinate_zero :
    Tendsto (fun z => Real.exp (M4Cutoff.L z)) atTop (𝓝 0) := by
  have hd : Tendsto (fun z : ℝ => 1+2*Real.exp (-3*z)) atTop (𝓝 1) := by
    simpa using ((decay (b:=3) (by norm_num)).const_mul 2).const_add 1
  have h := (decay (b:=2) (by norm_num)).div hd one_ne_zero
  change Tendsto (fun z : ℝ => Real.exp (-2*z)/(1+2*Real.exp (-3*z))) atTop (𝓝 (0/1:ℝ)) at h
  simpa only [vertical_coordinate_formula, zero_div] using h

theorem entropy_profile_zero : Tendsto M4Cutoff.H atTop (𝓝 0) := by
  have hd : Tendsto (fun z : ℝ => 1+2*Real.exp (-3*z)) atTop (𝓝 1) := by
    simpa using ((decay (b:=3) (by norm_num)).const_mul 2).const_add 1
  have hlog : Tendsto (fun z : ℝ => Real.log (1+2*Real.exp (-3*z))) atTop (𝓝 0) := by
    have h := (Real.continuousAt_log one_ne_zero).tendsto.comp hd
    change Tendsto (fun z : ℝ => Real.log (1+2*Real.exp (-3*z))) atTop (𝓝 (Real.log 1)) at h
    simpa only [Real.log_one] using h
  have hn : Tendsto (fun z : ℝ => 6*z*Real.exp (-3*z)) atTop (𝓝 0) := by
    simpa [mul_assoc,neg_mul,Real.rpow_one] using
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 3 (by norm_num)).const_mul 6
  have he (z : ℝ) : M4Cutoff.H z = Real.log (1+2*Real.exp (-3*z)) +
      (6*z*Real.exp (-3*z))/(1+2*Real.exp (-3*z)) := by
    rw [H_alt]
    have h1 : 0 < Real.exp (3*z)+2 := by positivity
    have h2 : 0 < 1+2*Real.exp (-3*z) := by positivity
    rw [show (-3:ℝ)*z = -(3*z) by ring, Real.exp_neg]
    have hp := (Real.exp_pos (3*z)).ne'
    congr 1
    field_simp [hp]
  have hn' := hn.div hd one_ne_zero
  change Tendsto (fun z : ℝ => (6*z*Real.exp (-3*z))/(1+2*Real.exp (-3*z))) atTop (𝓝 (0/1:ℝ)) at hn'
  rw [zero_div] at hn'
  have h := hlog.add hn'
  change Tendsto (fun z : ℝ => Real.log (1+2*Real.exp (-3*z)) + (6*z*Real.exp (-3*z))/(1+2*Real.exp (-3*z))) atTop (𝓝 ((0:ℝ)+0)) at h
  simpa only [← he,add_zero] using h

theorem payoff_tendsto_zero_coordinate {a t : ℝ} (ha : 0 < a) (ht : t < 1) :
    Tendsto (fun z => F.real t z a) atTop (𝓝 (offset a t)) := by
  have hp := (Real.continuousAt_rpow_const 0 (1-t)
    (.inr (sub_pos.mpr ht).le)).tendsto.comp vertical_coordinate_zero
  have hf : Tendsto (fun z => varying a (t,Real.exp (M4Cutoff.L z)) - M4Cutoff.H z)
      atTop (𝓝 (offset a t)) := by
    simpa [varying,Real.zero_rpow (sub_pos.mpr ht).ne'] using
      ((hp.const_mul (coeff a t)).add_const (offset a t)).sub entropy_profile_zero
  simpa only [payoff_separation ha ht] using hf

theorem endpoint_le_actualEnvelope {a t : ℝ} (ha : 0 < a) (ht : t < 1) :
    offset a t ≤ actualEnvelope a t := by
  apply le_of_tendsto (payoff_tendsto_zero_coordinate ha ht)
  filter_upwards [eventually_ge_atTop (0:ℝ)] with z hz
  exact le_csSup (actual_values_bdd ha ht) ⟨z,hz,rfl⟩

/-- Adding the closed-coordinate endpoint payoff does not change the actual
supremum. Thus no unproved strict positivity constraint on the optimizer. -/
theorem actualEnvelope_eq_sup_with_endpoint {a t : ℝ} (ha : 0 < a) (ht : t < 1) :
    actualEnvelope a t =
      sSup (insert (offset a t) ((fun z => F.real t z a) '' Ici (0:ℝ))) := by
  have hbd : BddAbove (insert (offset a t) ((fun z => F.real t z a) '' Ici (0:ℝ))) := by
    refine ⟨actualEnvelope a t,?_⟩
    intro y hy
    rcases Set.mem_insert_iff.mp hy with rfl | hy
    · exact endpoint_le_actualEnvelope ha ht
    · exact le_csSup (actual_values_bdd ha ht) hy
  apply le_antisymm
  · exact csSup_le_csSup hbd (actual_values_nonempty a t) (Set.subset_insert _ _)
  · apply csSup_le ⟨_,Set.mem_insert _ _⟩
    intro y hy
    rcases Set.mem_insert_iff.mp hy with rfl | hy
    · exact endpoint_le_actualEnvelope ha ht
    · exact le_csSup (actual_values_bdd ha ht) hy

/-- No loss of a physical determinant/bead coordinate: z≥0 hits precisely
(0,1/3]; its missing endpoint is handled by the preceding limit. -/
theorem vertical_coordinate_image :
    (fun z => Real.exp (M4Cutoff.L z)) '' Ici (0:ℝ) = Ioc 0 (1/3:ℝ) := by
  let u := fun z : ℝ => Real.exp (M4Cutoff.L z)
  have h0 : u 0 = 1/3 := by norm_num [u,vertical_coordinate_formula,Real.exp_zero]
  have hcont : Continuous u := continuous_iff_continuousAt.mpr
    (fun z => Real.continuous_exp.continuousAt.comp' (f := M4Cutoff.L) (M4Cutoff.L_derivative z).continuousAt)
  have hmax (z : ℝ) (hz : 0 ≤ z) : u z ≤ 1/3 := by
    let x := Real.exp (-z)
    have hx : x ≤ 1 := by
      dsimp [x]
      rw [← Real.exp_zero,Real.exp_le_exp]
      linarith
    have hx0 : 0 < x := Real.exp_pos _
    have h2 : Real.exp (-2*z) = x^2 := by
      change Real.exp (-2*z) = (Real.exp (-z))^2
      rw [← Real.exp_nat_mul]
      push_cast
      ring_nf
    have h3 : Real.exp (-3*z) = x^3 := by
      change Real.exp (-3*z) = (Real.exp (-z))^3
      rw [← Real.exp_nat_mul]
      push_cast
      ring_nf
    change Real.exp (M4Cutoff.L z) ≤ 1/3
    rw [vertical_coordinate_formula,h2,h3]
    apply (div_le_iff₀ (by positivity : 0 < 1+2*x^3)).2
    nlinarith only [mul_nonneg (sq_nonneg (1-x)) (show 0 ≤ 1+2*x by positivity)]
  ext y
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact ⟨Real.exp_pos _,hmax z hz⟩
  · intro hy
    have hsmall : ∀ᶠ z in atTop, u z < y :=
      vertical_coordinate_zero.eventually (gt_mem_nhds hy.1)
    obtain ⟨Z,hZ,hlt⟩ := ((eventually_ge_atTop (0:ℝ)).and hsmall).exists
    have him := intermediate_value_Icc' hZ hcont.continuousOn
      (show y ∈ Icc (u Z) (u 0) from ⟨hlt.le,h0.symm ▸ hy.2⟩)
    obtain ⟨z,hz,heq⟩ := him
    exact ⟨z,hz.1,heq⟩

#print axioms vertical_coordinate_image
#print axioms actualEnvelope_eq_sup_with_endpoint
end PlatypusV2.M4LiteralIntegralVerticalEndpoint

module
public import PlatypusV2.StableNumerals
public import PlatypusV2.M4LiteralIntegralVerticalEndpoint
public import PlatypusV2.M4ClockCoordinates
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Tactic.FieldSimp

/-! Proof development for the named mathematical module.


 -/
@[expose] public section

local notation "r3ₛ" => (@OfNat.ofNat ℝ 3 (@instOfNatAtLeastTwo ℝ 3 Real.instNatCast PlatypusV2.StableNumerals.three))
namespace PlatypusV2.M4LiteralIntegralManuscriptCrosswalk

private theorem legacy_binEntropy_unfold (p : ℝ) : Real.binEntropy p =
    p * Real.log p⁻¹ + (1 - p) * Real.log (1 - p)⁻¹ := by
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  simp only [Real.negMulLog_def, Real.log_inv]
  ring

open Set MeasureTheory
open scoped Interval
open M4ActualGrid M4ExplicitClock M4Cutoff M4QutritProfile M4ReferenceSlope
open M4LiteralIntegralActualEnvelope M4LiteralIntegralVerticalEndpoint

/-- The printed y=a_paper/(2r) is the native y=(log s)/r. -/
theorem printed_clock_parameter (s t : ℝ) (ht : t < 1) :
    (2*Real.log s)/(2*(1-t)) = M4ExplicitClock.y (Real.log s) t := by
  unfold M4ExplicitClock.y
  field_simp [(sub_pos.mpr ht).ne']

/-- The ratio in the printed Phi and w really is b(t)/b(0). -/
theorem printed_clock_b (a t : ℝ) :
    b a t = 3*(q a t/(q a t+2))-1 := by
  have hq : 0 < q a t+2 := by unfold q; positivity
  unfold b
  field_simp [hq.ne']
  ring

/-- Native l = the printed Z^r, with y in native units. -/
theorem printed_clock_l (a t : ℝ) :
    l a t = (Real.exp (2*y a t)+2*Real.exp (-(y a t)))^(1-t) := by
  have hp : 0 < Real.exp (3*y a t)+2 := by positivity
  have hz : Real.exp (-M4Cutoff.L (y a t)) =
      Real.exp (2*y a t)+2*Real.exp (-(y a t)) := by
    rw [M4Cutoff.L,neg_sub,Real.exp_sub,Real.exp_log hp,div_eq_mul_inv,
      ← Real.exp_neg, add_mul, ← Real.exp_add]
    rw [show 3*y a t + -(y a t)=2*y a t by ring]
  rw [← hz,← Real.exp_mul]
  unfold l
  congr 1
  ring

theorem fQ_zero_endpoint : fQ 0 = 0 := by
  rw [fQ_physical_profile (u:=0) (x:=1) (by norm_num) (by norm_num)
    (by norm_num [cubeBead])]
  simp [ternaryEntropy]

/-- Forward profile normalization, complementing the existing checked
physical_qutrit_coordinate (positive u → z) in M4ClockPayoff. -/
theorem fQ_at_vertical {z : ℝ} (hz : 0 ≤ z) :
    fQ (Real.exp (M4Cutoff.L z)) = M4Cutoff.H z := by
  let v := Real.exp z
  have hv : 1 ≤ v := by dsimp [v]; simpa using Real.exp_monotone hz
  have hvp : 0 < v := Real.exp_pos _
  have hd : 0 < v^3+2 := by positivity
  have he3 : Real.exp (3*z) = v^3 := by
    rw [show 3*z=z+z+z by ring,Real.exp_add,Real.exp_add]
    change v*v*v=v^3
    ring
  have hbead : beadScaled v/3=Real.exp (M4Cutoff.L z) := by
    rw [M4Cutoff.L,Real.exp_sub,he3,Real.exp_log hd]
    change 3*v/(v^3+2)/3=v/(v^3+2)
    ring
  have h := scaled_profile_agrees hv
  change fQ (beadScaled v/3) = ternaryEntropy (tCoord v) at h
  rw [hbead] at h
  rw [h,M4Cutoff.H,he3,ternaryEntropy,legacy_binEntropy_unfold,tCoord,
    show 1-v^3/(v^3+2)=2/(v^3+2) by field_simp [hd.ne']; ring]
  rw [Real.log_inv,Real.log_inv,Real.log_div (pow_pos hvp _).ne' hd.ne',
    Real.log_div (by norm_num : (2:ℝ) ≠ 0) hd.ne',← he3,Real.log_exp,he3]
  field_simp [hd.ne']
  ring

/-- Derivative-defined K=w'−cw from the printed clock. -/
noncomputable def texPayoff (a t u : ℝ) : ℝ :=
  (deriv (w a) t-c a t*w a t)*u^(1-t)-fQ u-c a t

theorem texPayoff_pos_coordinate {a t z : ℝ} (ha : 0 < a) (ht : t < 1) (hz : 0 ≤ z) :
    texPayoff a t (Real.exp (M4Cutoff.L z)) = F.real t z a := by
  unfold texPayoff
  rw [(wDer a t ha ht).deriv]
  exact slope_eq_payoff ha ht (Real.exp_pos _) rfl (fQ_at_vertical hz).symm

theorem texPayoff_zero_coordinate {a t : ℝ} (ha : 0 < a) (ht : t < 1) :
    texPayoff a t 0 = offset a t := by
  unfold texPayoff offset c
  rw [Real.zero_rpow (sub_pos.mpr ht).ne', fQ_zero_endpoint, calibration a t ha ht]
  change _ = M4Cutoff.H (y a t) -
    coeff a t * Real.exp ((1-t)*M4Cutoff.L (y a t))
  ring

noncomputable def texEnvelope (a t : ℝ) : ℝ :=
  sSup (texPayoff a t '' Icc (0:ℝ) (1/r3ₛ))

theorem image_tex_eq_insert {a t : ℝ} (ha : 0 < a) (ht : t < 1) :
    texPayoff a t '' Icc (0:ℝ) (1/3) =
      insert (offset a t) ((fun z => F.real t z a) '' Ici (0:ℝ)) := by
  ext E
  constructor
  · rintro ⟨u,hu,rfl⟩
    rcases eq_or_lt_of_le hu.1 with h0|hu0
    · rw [← h0,texPayoff_zero_coordinate ha ht]
      exact Set.mem_insert _ _
    · obtain ⟨z,hz,hr,_⟩ := physical_qutrit_coordinate ⟨hu0,hu.2⟩
      rw [← hr,texPayoff_pos_coordinate ha ht hz]
      exact Set.mem_insert_of_mem _ ⟨z,hz,rfl⟩
  · intro hm
    rcases Set.mem_insert_iff.mp hm with rfl|hm
    · exact ⟨0,by norm_num,texPayoff_zero_coordinate ha ht⟩
    · obtain ⟨z,hz,rfl⟩ := hm
      have hzu : Real.exp (M4Cutoff.L z) ∈ Ioc (0:ℝ) (1/3) := by
        rw [← vertical_coordinate_image]
        exact ⟨z,hz,rfl⟩
      exact ⟨_,⟨hzu.1.le,hzu.2⟩,texPayoff_pos_coordinate ha ht hz⟩

theorem texEnvelope_eq_actual {a t : ℝ} (ha : 0 < a) (ht : t < 1) :
    texEnvelope a t = actualEnvelope a t := by
  unfold texEnvelope
  rw [image_tex_eq_insert ha ht]
  exact (actualEnvelope_eq_sup_with_endpoint ha ht).symm

/-- The Lebesgue interval integrals agree under the exact parameterization.
No chosen value at t=0 or t=1 enters this equality. -/
theorem tex_integral_eq_actual (a : ℝ) (ha : 0 < a)
    (T : ℝ) (hT0 : 0 ≤ T) (hT1 : T < 1)
    (hz : ∀ t ∈ Ioo T 1, ∀ z ≥ 0, F.real t z a ≤ 0) :
    (∫ t in 0..1, texEnvelope a t) = ∫ t in 0..1, actualEnvelope a t := by
  have hz' (t : ℝ) (ht : t ∈ Ioo T 1) : actualEnvelope a t=0 := by
    apply le_antisymm _ (actualEnvelope_nonneg ha ht.2)
    apply csSup_le (actual_values_nonempty _ _)
    rintro _ ⟨z,hz0,rfl⟩
    exact hz t ht z hz0
  have hpre : IntervalIntegrable (actualEnvelope a) volume 0 T :=
    (actualEnvelope_continuousOn ha hT1).intervalIntegrable_of_Icc hT0
  have htail : IntervalIntegrable (actualEnvelope a) volume T 1 :=
    (intervalIntegrable_const (c := (0:ℝ))).congr_uIoo (by
      intro x hx
      exact (hz' x (by simpa [uIoo_of_le hT1.le] using hx)).symm)
  have hactual := hpre.trans htail
  have heq : EqOn (actualEnvelope a) (texEnvelope a) (uIoo (0:ℝ) 1) := by
    intro x hx
    have h : x ∈ Ioo (0:ℝ) 1 := by simpa [uIoo_of_le (by norm_num : (0:ℝ) ≤ 1)] using hx
    exact (texEnvelope_eq_actual ha h.2).symm
  have htex := hactual.congr_uIoo heq
  apply le_antisymm
  · exact intervalIntegral.integral_mono_on_of_le_Ioo (by norm_num) htex hactual
      (fun t ht => (texEnvelope_eq_actual ha ht.2).le)
  · exact intervalIntegral.integral_mono_on_of_le_Ioo (by norm_num) hactual htex
      (fun t ht => (texEnvelope_eq_actual ha ht.2).ge)

/-- Exact bit conversion: dividing both physical one-shot value and baseline
by ln 2 gives excess (Q−baseline)/ln 2, never a rounded numeric factor. -/
theorem excess_bits_le {Q baseline integralDefect : ℝ}
    (h : Q ≤ baseline+integralDefect) :
    Q/Real.log 2 - baseline/Real.log 2 ≤ integralDefect/Real.log 2 := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [← sub_div]
  exact div_le_div_of_nonneg_right (sub_le_iff_le_add.mpr (by simpa [add_comm] using h)) hlog.le

theorem excess_bits_lt_of_rational_cap {Q baseline integralDefect : ℝ} {b : ℚ}
    (h : Q ≤ baseline+integralDefect) (hcap : integralDefect < (b:ℝ)*Real.log 2) :
    Q/Real.log 2 - baseline/Real.log 2 < (b:ℝ) :=
  (excess_bits_le h).trans_lt ((div_lt_iff₀ (Real.log_pos (by norm_num))).2 hcap)

#print axioms tex_integral_eq_actual
#print axioms excess_bits_lt_of_rational_cap
end PlatypusV2.M4LiteralIntegralManuscriptCrosswalk

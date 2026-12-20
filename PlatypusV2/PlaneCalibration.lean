module
public import PlatypusV2.PlaneConcavity
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Tactic.Positivity

@[expose] public section

open Set
namespace PlatypusV2.PlaneCalibration
open PlaneConcavity

noncomputable def bead (b u : ℝ) : ℝ := u^b * (1-u)^(1-b)
noncomputable def slot (b a : ℝ) : ℝ := 1-a*(1-b)
noncomputable def clock (b a : ℝ) : ℝ :=
  let x := slot b a
  x*a/((1-a)*bead b x)

theorem calibrated_clock_properties {b a : ℝ} (hb : 0 ≤ b) (hb' : b < 1)
    (ha : 0 < a) (ha' : a < 1) :
    let x := slot b a
    let d := clock b a
    0 < d ∧ x ∈ Icc b 1 ∧
      ∀ u ∈ Icc b 1, u + d*bead b u ≤ x + d*bead b x := by
  let x := slot b a
  let d := clock b a
  have hl : 0 < 1-b := sub_pos.mpr hb'
  have ht : 0 < 1-a := sub_pos.mpr ha'
  have hxb : b ≤ x := by
    change b ≤ 1-a*(1-b)
    nlinarith [mul_nonneg ht.le hl.le]
  have hx1 : x < 1 := by unfold x slot; nlinarith [mul_pos ha hl]
  have hx : 0 < x := by
    have hh : 0 < (1-a)*(1-b) := mul_pos ht hl
    unfold x slot
    linarith only [show b ≤ 1-a*(1-b) by exact hxb, hb, show 0 < 1-a*(1-b)-b by nlinarith only [hh]]
  have hx2 : 0 < 1-x := sub_pos.mpr hx1
  have hg : 0 < bead b x := by unfold bead; positivity
  have hd : 0 < d := by unfold d clock; change 0 < x*a/((1-a)*bead b x); positivity
  refine ⟨hd, ⟨hxb,hx1.le⟩, ?_⟩
  intro u hu
  have hu0 : 0 ≤ u := hb.trans hu.1
  have hs := Real.geom_mean_le_arith_mean2_weighted hb hl.le
    (div_nonneg hu0 hx.le) (div_nonneg (sub_nonneg.mpr hu.2) hx2.le) (by ring)
  rw [Real.div_rpow hu0 hx.le, Real.div_rpow (sub_nonneg.mpr hu.2) hx2.le,
    div_mul_div_comm] at hs
  change bead b u / bead b x ≤ _ at hs
  have hw := mul_le_mul_of_nonneg_left hs (show 0 ≤ x*a/(1-a) by positivity)
  have hw₁ : x*a/(1-a)*(bead b u/bead b x) = d*bead b u := by
    change _ = x*a/((1-a)*bead b x)*bead b u
    field_simp [ht.ne',hg.ne']
  have hw₂ : u + x*a/(1-a)*(b*(u/x)+(1-b)*((1-u)/(1-x))) = x + d*bead b x := by
    change _ = x + (x*a/((1-a)*bead b x))*bead b x
    have hxx : 1-x = a*(1-b) := by unfold x slot; ring
    have hrewrite : x*a/(1-a)*(b*(u/x)+(1-b)*((1-u)/(1-x))) =
        (a*b*u+x*(1-u))/(1-a) := by
      rw [hxx]
      field_simp [hx.ne',ht.ne',ha.ne',hl.ne']
    rw [hrewrite]
    field_simp [ht.ne',hg.ne']
    unfold x slot
    ring
  rw [hw₁] at hw
  linarith only [hw,hw₂]

theorem calibrated_value {b a : ℝ} (hb : 0 ≤ b) (hb' : b < 1)
    (ha : 0 < a) (ha' : a < 1) (s : ℝ) :
    let x := slot b a
    let d := clock b a
    Real.log (x+d*bead b x)+a*(s-Real.log d) = J (1-b) s a := by
  let x := slot b a
  let d := clock b a
  have hx : 0 < x := by
    unfold x slot
    nlinarith [mul_nonneg ha.le hb]
  have hx2 : 0 < 1-x := by unfold x slot; nlinarith [mul_pos ha (sub_pos.mpr hb')]
  have ht : 0 < 1-a := sub_pos.mpr ha'
  have hg : 0 < bead b x := by unfold bead; positivity
  have hs : x+d*bead b x = x/(1-a) := by
    change x+x*a/((1-a)*bead b x)*bead b x = _
    field_simp [hg.ne',ht.ne']
    ring
  have hlog : Real.log d = Real.log x + Real.log a - Real.log (1-a) -
      (b*Real.log x+(1-b)*Real.log (1-x)) := by
    change Real.log (x*a/((1-a)*bead b x)) = _
    rw [Real.log_div (by positivity : x*a ≠ 0) (by positivity : (1-a)*bead b x ≠ 0),
      Real.log_mul hx.ne' ha.ne', Real.log_mul ht.ne' hg.ne']
    unfold bead
    rw [Real.log_mul (by positivity : x^b ≠ 0) (by positivity : (1-x)^(1-b) ≠ 0),
      Real.log_rpow hx, Real.log_rpow hx2]
    ring
  change Real.log (x+d*bead b x)+a*(s-Real.log d) = _
  rw [hs,hlog,Real.log_div hx.ne' ht.ne']
  rw [show J (1-b) s a = Real.binEntropy a + a*s - Real.binEntropy x by
    unfold J x slot
    rw [Real.binEntropy_one_sub]
    congr 2 ; ring]
  simp only [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog_def]
  have hu : 1-a+a*b = x := by unfold x slot; ring
  have hv : a*(1-b) = 1-x := by unfold x slot; ring
  linear_combination (Real.log x)*hu + (Real.log (1-x))*hv

#print axioms calibrated_clock_properties
#print axioms calibrated_value
end PlatypusV2.PlaneCalibration

module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

namespace PlatypusV2.M4CutoffShape
open Set

noncomputable def q (y : ℝ) : ℝ := Real.exp (3*y)
noncomputable def D (r y : ℝ) : ℝ :=
  3-r+1/y-3*q y/(q y-1)-3*(1-r)*q y/(q y+2)

theorem q_gt_one {y : ℝ} (hy : 0 < y) : 1 < q y := by
  unfold q
  exact Real.one_lt_exp_iff.mpr (by positivity)

theorem exp_gap_pos (w : ℝ) (hw : 0 < w) :
    2*w < Real.exp w - Real.exp (-w) := by
  let f := fun x : ℝ => Real.exp x - Real.exp (-x) - 2*x
  have hf (x : ℝ) : HasDerivAt f (Real.exp x + Real.exp (-x)-2) x := by
    have h : HasDerivAt (fun u : ℝ => Real.exp (-u)) (-(Real.exp (-x))) x := by
      simpa only [Pi.neg_apply,id_eq,mul_neg_one] using ((hasDerivAt_id x).neg).exp
    have d := (((Real.hasDerivAt_exp x).sub h).sub ((hasDerivAt_id x).const_mul 2))
    change HasDerivAt f _ x at d
    refine d.congr_deriv ?_
    ring
  have hmono : StrictMonoOn f (Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici 0)
    · intro x _
      exact (hf x).continuousAt.continuousWithinAt
    · intro x hx
      rw [(hf x).deriv]
      have hx' : 0 < x := by simpa only [interior_Ici,mem_Ioi] using hx
      have he := Real.one_lt_exp_iff.mpr hx'
      have hp := Real.exp_pos x
      rw [Real.exp_neg]
      have hh : (2:ℝ) - Real.exp x < 1 / Real.exp x := by
        apply (lt_div_iff₀ hp).2
        nlinarith [sq_pos_of_pos (show 0 < Real.exp x - 1 by linarith)]
      rw [← one_div]
      linarith
  have h := hmono (show (0:ℝ) ∈ Ici 0 by simp) (show w ∈ Ici 0 from mem_Ici.mpr hw.le) hw
  dsimp [f] at h
  simp at h
  linarith

/-- The hyperbolic remainder strictly dominates the rational term in D'. -/
theorem basic_curvature_gap (y : ℝ) (hy : 0 < y) :
    9*q y/(q y-1)^2 < 1/y^2 := by
  let w := 3*y/2
  have hw : 0 < w := by dsimp [w]; positivity
  have hp : 0 < Real.exp w := Real.exp_pos _
  have hsq : (Real.exp w)^2 = q y := by
    rw [← Real.exp_nat_mul]
    unfold q w
    congr 1
    push_cast
    ring
  have hs := exp_gap_pos w hw
  have hs' : 3*y*Real.exp w < q y-1 := by
    rw [Real.exp_neg] at hs
    have h := mul_lt_mul_of_pos_right hs hp
    have hi : (Real.exp w)⁻¹ * Real.exp w = 1 := inv_mul_cancel₀ hp.ne'
    dsimp [w] at h ⊢
    nlinarith [hsq,hi,h]
  have hleft : 0 ≤ 3*y*Real.exp w := by positivity
  have hright : 0 < q y-1 := sub_pos.mpr (q_gt_one hy)
  have h := pow_lt_pow_left₀ hs' hleft (by decide : 2 ≠ 0)
  apply (div_lt_div_iff₀ (sq_pos_of_pos hright) (sq_pos_of_pos hy)).2
  calc
    9*q y*y^2 = (3*y*Real.exp w)^2 := by rw [← hsq]; ring
    _ < (q y-1)^2 := h
    _ = 1*(q y-1)^2 := by ring

theorem hasDerivAt_D (r y : ℝ) (hy : 0 < y) :
    HasDerivAt (D r)
      (-(1/y^2) + 9*q y/(q y-1)^2 - 18*(1-r)*q y/(q y+2)^2) y := by
  have hq : HasDerivAt q (q y * 3) y := by
    exact ((hasDerivAt_id y).const_mul 3).exp.congr_deriv (by simp [q])
  have hm : q y-1 ≠ 0 := (sub_pos.mpr (q_gt_one hy)).ne'
  have hp : q y+2 ≠ 0 := by have h := q_gt_one hy; linarith
  have h1 := (hasDerivAt_const y (1:ℝ)).div (hasDerivAt_id y) hy.ne'
  have h2 := (hq.const_mul 3).div (hq.sub_const 1) hm
  have h3 := (hq.const_mul (3*(1-r))).div (hq.add_const 2) hp
  convert (((h1.const_add (3-r)).sub h2).sub h3) using 1
  · rfl
  · simp only [id_eq,mul_one,zero_mul,zero_sub]
    field_simp [hy.ne',hm,hp]
    ring

theorem D_strictAntiOn (r : ℝ) (hr : r ≤ 1) : StrictAntiOn (D r) (Ioi 0) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioi 0)
  · intro y hy
    exact (hasDerivAt_D r y hy).continuousAt.continuousWithinAt
  · intro y hy
    have hy' : 0 < y := interior_subset hy
    rw [(hasDerivAt_D r y hy').deriv]
    have h := basic_curvature_gap y hy'
    have hq₀ : 0 ≤ q y := (Real.exp_pos _).le
    have hn : 0 ≤ 18*(1-r)*q y/(q y+2)^2 := by positivity
    linarith

#print axioms basic_curvature_gap
#print axioms hasDerivAt_D
#print axioms D_strictAntiOn
end PlatypusV2.M4CutoffShape

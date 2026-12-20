module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section

namespace PlatypusV2.M4DirectBoundary

noncomputable def normalizedEndpoint (a : ℝ) : ℝ :=
  let r : ℝ := 189/256
  let w := a/r
  let u := Real.exp (-3*w)
  let g := Real.log (1+2*u)
  let L := -2*w-g
  let H := g+6*w*u/(1+2*u)
  let K := 9*w*Real.exp (-w)*Real.exp ((1-r)*L)/((1-u)*r)
  K*(Real.exp (-r*Real.log 3)-Real.exp (r*L))+H-Real.log 3

private theorem uTinyLower : (0.4599556:ℝ) ≤ Real.exp (-0.776625:ℝ) := by
  have h := (abs_sub_le_iff.mp
    (Real.exp_bound (x := (-0.776625:ℝ)) (n := 12) (by norm_num) (by decide))).2
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  linarith

private theorem uTinyUpper : Real.exp (-0.77662485:ℝ) ≤ 0.4599560 := by
  have h := (abs_sub_le_iff.mp
    (Real.exp_bound (x := (-0.77662485:ℝ)) (n := 12) (by norm_num) (by decide))).1
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  linarith

private theorem ehUpper : Real.exp (-0.5177499:ℝ) ≤ 0.595861 := by
  have h := (abs_sub_le_iff.mp
    (Real.exp_bound (x := (-0.5177499:ℝ)) (n := 12) (by norm_num) (by decide))).1
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  linarith

private theorem etUpper : Real.exp ((67/256)*(-1.3883488):ℝ) ≤ 0.695339 := by
  have h := (abs_sub_le_iff.mp
    (Real.exp_bound (x := ((67/256)*(-1.3883488):ℝ)) (n := 12) (by norm_num) (by decide))).1
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  linarith

private theorem e0Upper : Real.exp (-(189/256)*1.098612:ℝ) ≤ 0.444377 := by
  have h := (abs_sub_le_iff.mp
    (Real.exp_bound (x := (-(189/256)*1.098612:ℝ)) (n := 12) (by norm_num) (by decide))).1
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  linarith

private theorem eLTinyLower : (0.5989972:ℝ) ≤ Real.exp ((189/256)*(-1.388353)/2:ℝ) := by
  have h := (abs_sub_le_iff.mp
    (Real.exp_bound (x := ((189/256)*(-1.388353)/2:ℝ)) (n := 12) (by norm_num) (by decide))).2
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  linarith

private theorem log_bounds_input (x : ℝ) (hx : 0 ≤ x) :
    (1+x/(1+x))/(1-x/(1+x)) = 1+2*x := by
  have h1 : 0 < 1+x := by linarith
  have h2 : 1-x/(1+x) ≠ 0 := by
    have hh : x/(1+x)<1 := (div_lt_iff₀ h1).2 (by linarith)
    linarith
  field_simp [h1.ne',h2]
  ring

private theorem logGLo : (0.352849:ℝ) ≤ Real.log (1+2*(0.211559:ℝ)) := by
  have h := Real.sum_range_le_log_div (x := (0.211559:ℝ)/(1+0.211559))
    (by norm_num) (by norm_num) 9
  rw [log_bounds_input _ (by norm_num)] at h
  norm_num [Finset.sum_range_succ] at h
  linarith

private theorem logGHi : Real.log (1+2*(0.211560:ℝ)) ≤ 0.352853 := by
  have h := Real.log_div_le_sum_range_add (x := (0.211560:ℝ)/(1+0.211560))
    (by norm_num) (by norm_num) 9
  rw [log_bounds_input _ (by norm_num)] at h
  norm_num [Finset.sum_range_succ] at h
  linarith

private theorem log3Lo : (1.098612:ℝ) ≤ Real.log 3 := by
  have h := Real.sum_range_le_log_div (x := (1/2:ℝ)) (by norm_num) (by norm_num) 12
  norm_num [Finset.sum_range_succ] at h
  linarith

theorem boundary67_negative (a : ℝ) (ha₀ : (38224508584003/10^14:ℝ) ≤ a)
    (ha₁ : a ≤ (38224508584005/10^14:ℝ)) : normalizedEndpoint a < 0 := by
  let r : ℝ := 189/256
  let w := a/r
  let u := Real.exp (-3*w)
  let g := Real.log (1+2*u)
  let L := -2*w-g
  let H := g+6*w*u/(1+2*u)
  let K := 9*w*Real.exp (-w)*Real.exp ((1-r)*L)/((1-u)*r)
  have hW₀ : (0.5177499:ℝ) ≤ w := by dsimp [w,r]; linarith
  have hW₁ : w ≤ 0.5177500 := by dsimp [w,r]; linarith
  have hw : 0 < w := by linarith
  have hr : 0 < r := by norm_num [r]
  have hu : 0 < u := Real.exp_pos _
  have heqU : u = Real.exp (-3*w/2)*Real.exp (-3*w/2) := by
    rw [← Real.exp_add]
    unfold u
    congr 1
    ring
  have huTiny0 : (0.4599556:ℝ) ≤ Real.exp (-3*w/2) := uTinyLower.trans
    (Real.exp_le_exp.mpr (by linarith))
  have huTiny1 : Real.exp (-3*w/2) ≤ 0.4599560 := (Real.exp_le_exp.mpr (by linarith)).trans
    uTinyUpper
  have hU₀ : (0.211559:ℝ) ≤ u := by
    rw [heqU]
    have h := mul_le_mul huTiny0 huTiny0 (by norm_num) (Real.exp_pos _).le
    linarith
  have hU₁ : u ≤ 0.211560 := by
    rw [heqU]
    have h := mul_le_mul huTiny1 huTiny1 (Real.exp_pos _).le (by norm_num)
    linarith
  have hG₀ : (0.352849:ℝ) ≤ g := logGLo.trans
    (Real.log_le_log (by norm_num) (by linarith))
  have hG₁ : g ≤ 0.352853 := (Real.log_le_log (by positivity : 0 < 1+2*u) (by linarith)).trans logGHi
  have hL₀ : (-1.388353:ℝ) ≤ L := by dsimp only [L]; linarith
  have hL₁ : L ≤ -1.3883488 := by dsimp only [L]; linarith
  have hEw : Real.exp (-w) ≤ 0.595861 := (Real.exp_le_exp.mpr (by linarith)).trans ehUpper
  have hEt : Real.exp ((1-r)*L) ≤ 0.695339 := (Real.exp_le_exp.mpr
    (by dsimp only [r]; linarith)).trans etUpper
  have hE0 : Real.exp (-r*Real.log 3) ≤ 0.444377 := (Real.exp_le_exp.mpr
    (by dsimp only [r]; linarith [log3Lo])).trans e0Upper
  have htE : (0.5989972:ℝ) ≤ Real.exp (r*L/2) := eLTinyLower.trans
    (Real.exp_le_exp.mpr (by dsimp only [r]; linarith))
  have hEL : (0.358797:ℝ) ≤ Real.exp (r*L) := by
    rw [show r*L = r*L/2+r*L/2 by ring,Real.exp_add]
    have h := mul_le_mul htE htE (by norm_num) (Real.exp_pos _).le
    linarith
  have hp : 0 < 1-u := by linarith
  have hk : 0 ≤ K := by dsimp only [K]; positivity
  have hK : K ≤ 3.31677 := by
    dsimp only [K]
    have hN1 : 9*w*Real.exp (-w) ≤ (9*0.5177500*0.595861:ℝ) :=
      mul_le_mul (by linarith) hEw (Real.exp_pos _).le (by norm_num)
    have hN2 := mul_le_mul hN1 hEt (Real.exp_pos _).le
      (by norm_num : (0:ℝ) ≤ 9*0.5177500*0.595861)
    apply (div_le_iff₀ (mul_pos hp hr)).2
    exact hN2.trans (by dsimp only [r]; linarith)
  have hH : H ≤ 0.814665 := by
    have hN : 6*w*u ≤ (6*0.5177500*0.211560:ℝ) :=
      mul_le_mul (by linarith) hU₁ hu.le (by norm_num)
    have hF : 6*w*u/(1+2*u) ≤ 0.461812 := by
      apply (div_le_iff₀ (show 0 < 1+2*u by positivity)).2
      exact hN.trans (by linarith)
    dsimp only [H]
    linarith
  have hGap : Real.exp (-r*Real.log 3)-Real.exp (r*L) ≤ (0.444377-0.358797:ℝ) :=
    sub_le_sub hE0 hEL
  have hTerm := (mul_le_mul_of_nonneg_left hGap hk).trans
    (mul_le_mul_of_nonneg_right hK (by norm_num : (0:ℝ) ≤ 0.444377-0.358797))
  change K*(Real.exp (-r*Real.log 3)-Real.exp (r*L))+H-Real.log 3 < 0
  linarith only [hTerm,hH,log3Lo]

#print axioms boundary67_negative
end PlatypusV2.M4DirectBoundary

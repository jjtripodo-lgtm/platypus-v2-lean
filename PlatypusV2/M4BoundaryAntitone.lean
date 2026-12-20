module

public import PlatypusV2.M4PayoffTimeSigned
public import PlatypusV2.M4MinimalSignedTangent

@[expose] public section

namespace PlatypusV2.M4BoundaryZero
open Set M4IntervalTail M4CutoffShape M4MinimalSignedTangent

private theorem pos_coeff {a t : ℝ} (ha : 0 < a) (ht : t < 1) : 0 < coeff a t := by
  unfold coeff M4Cutoff.A
  have h1 : 0 < 1 - t := sub_pos.mpr ht
  have hw : 0 < a / (1-t) := div_pos ha h1
  rw [slope_closed _ hw]
  have hq : 0 < Real.exp (3*(a/(1-t))) - 1 := sub_pos.mpr (q_gt_one hw)
  positivity

private theorem Lzero_gap (x : ℝ) : M4Cutoff.L x ≤ M4Cutoff.L 0 := by
  have h₂ : 3*Real.exp x ≤ Real.exp (3*x)+2 := by
    have hf : 0 ≤ (Real.exp x-1)^2*(Real.exp x+2) := by positivity
    have he : Real.exp (3*x) = (Real.exp x)^3 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [he]
    exact sub_nonneg.mp (calc
      0 ≤ (Real.exp x-1)^2*(Real.exp x+2) := hf
      _ = (Real.exp x)^3+2-3*Real.exp x := by ring)
  have hh := Real.log_le_log (show (0:ℝ)<3*Real.exp x by positivity) h₂
  rw [Real.log_mul (by norm_num : (3:ℝ) ≠ 0) (Real.exp_pos _).ne',Real.log_exp] at hh
  have hL : M4Cutoff.L 0 = -Real.log 3 := by norm_num [M4Cutoff.L]
  rw [hL]
  unfold M4Cutoff.L
  linarith

theorem boundary_antitone_of_nonpos (a c : ℝ) (ha : 0 < a)
    (hD : ∀ t ∈ Ico c 1, D (1-t) (a/(1-t)) ≤ 0) :
    AntitoneOn (fun t => M4Cutoff.payoff (1-t) (a/(1-t)) 0) (Ico c 1) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ico _ _) ?_ ?_ ?_
  · intro t ht
    exact (payoff_signed_derivative t 0 _ ha ht.2).continuousAt.continuousWithinAt
  · intro t ht
    have ht' : t ∈ Ico c 1 := interior_subset ht
    exact (payoff_signed_derivative t 0 _ ha ht'.2).differentiableAt.differentiableWithinAt
  · intro t ht
    have ht' : t ∈ Ico c 1 := interior_subset ht
    let r := 1-t
    let w := a/r
    let s := M4Cutoff.L 0-M4Cutoff.L w
    have hr : 0 < r := sub_pos.mpr ht'.2
    have hw : 0 < w := div_pos ha hr
    have hs : 0 ≤ s := sub_nonneg.mpr (Lzero_gap w)
    have hcoef : 1+w*D r w ≤ 1 := by
      linarith [mul_nonpos_of_nonneg_of_nonpos hw.le (hD t ht')]
    rw [(payoff_signed_derivative t 0 _ ha ht'.2).deriv]
    exact mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (pos_coeff ha ht'.2).le (Real.exp_pos _).le)
      (time_nonpos hr (Or.inl ⟨hcoef,hs⟩))

#print axioms boundary_antitone_of_nonpos
end PlatypusV2.M4BoundaryZero

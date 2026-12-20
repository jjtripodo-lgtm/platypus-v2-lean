module

public import PlatypusV2.M4NativeDAnchors
public import PlatypusV2.M4PayoffTimeSigned
public import PlatypusV2.M4MinimalSignedTangent
public import PlatypusV2.M4Envelope

@[expose] public section

/-! Exact original early-right envelope transport independent of interval
arithmetic, late cap assembly, and old monolithic M4BoundaryZero. -/
namespace PlatypusV2.M4NativeEarlyTransport
open Set M4CutoffShape M4Envelope M4MinimalSignedTangent

private theorem A_pos_early (r y : ℝ) (hy : 0 < y) : 0 < M4Cutoff.A r y := by
  unfold M4Cutoff.A
  rw [slope_closed _ hy]
  have hq : 0 < Real.exp (3*y)-1 := sub_pos.mpr (q_gt_one hy)
  positivity

theorem early_right_transport (R t₀ t₁ B : ℝ) (hR : 1 < R) (hroot : R^3=R^2+1)
    (ht₀ : 0 ≤ t₀) (ht : t₀ ≤ t₁) (ht₁ : t₁ ≤ 42/256)
    (hB : ∀ y, Real.log R/(1-t₀) ≤ y →
      M4Cutoff.payoff (1-t₀) (Real.log R/(1-t₀)) y ≤ B)
    {x : ℝ} (hx : Real.log R/(1-t₁) ≤ x) :
    M4Cutoff.payoff (1-t₁) (Real.log R/(1-t₁)) x ≤ B := by
  let a := Real.log R
  let w : ℝ → ℝ := fun u => a/(1-u)
  have ha : 0 < a := Real.log_pos hR
  apply right_bound_transport (fun u y => M4Cutoff.payoff (1-u) (w u) y) w ht _ _ hB hx
  · intro u hu v hv huv
    exact div_le_div_of_nonneg_left ha.le (by linarith [hv.2]) (by linarith)
  · intro u hu y hw
    have hu' : u < 1 := by linarith [hu.2]
    have hru : 0 < 1-u := sub_pos.mpr hu'
    have hwy : 0 < w u := div_pos ha hru
    have hdo : 0 ≤ D (1-u) (w u) :=
      M4NativeDAnchors.early_D_nonneg R u hR hroot ⟨ht₀.trans hu.1,hu.2.trans ht₁⟩
    have hL : M4Cutoff.L y ≤ M4Cutoff.L (w u) :=
      M4Cutoff.L_strictAntitone.antitoneOn hwy (hwy.trans_le hw) hw
    refine ⟨_,M4BoundaryZero.payoff_signed_derivative u y a ha hu',?_⟩
    have hcoef : 1 ≤ 1+w u*D (1-u) (w u) := by
      linarith [mul_nonneg hwy.le hdo]
    exact mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (div_pos (A_pos_early _ _ hwy) hru).le (Real.exp_pos _).le)
      (time_nonpos hru (Or.inr ⟨hcoef,sub_nonpos.mpr hL⟩))

#print axioms early_right_transport
end PlatypusV2.M4NativeEarlyTransport

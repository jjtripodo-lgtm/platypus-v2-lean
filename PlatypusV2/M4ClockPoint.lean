module
public import PlatBiasedFlow
public import PlatypusV2.M4ClockCorner

@[expose] public section

namespace PlatypusV2.M4SlackClock
open Finset Set HeterogeneousPlatypus
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem clockPartition_local
    (w φ dw c : ι → ℝ → ℝ) (T E : Finset ι → ℝ → ℝ)
    (P cost : Finset ι → ι → ℝ → ℝ)
    (t : ℝ)
    (hw : ∀ i, HasDerivAt (w i) (dw i t) t)
    (hw0 : ∀ i, 0 ≤ w i t)
    (hφ : ∀ i, HasDerivAt (φ i) (c i t * φ i t) t)
    (hφ0 : ∀ i, 0 < φ i t)
    (hT : ∀ S, HasDerivAt (T S) (-T S t * E S t) t)
    (hT0 : ∀ S, 0 ≤ T S t)
    (hpair : ∀ S i, i ∈ S → T (S.erase i) t = T S t * P S i t)
    (hE : ∀ S, (∑ i ∈ S, cost S i t) ≤ E S t)
    (hslope : ∀ S i, i ∈ S →
      (dw i t - c i t*w i t)*P S i t - cost S i t ≤ c i t) :
    ∃ D ≤ 0, HasDerivAt (fun t => clockPartition w T t / (∏ i, φ i t)) D t := by
  let F := clockPartition w T
  let B (t : ℝ) := ∏ i, φ i t
  let dF (t : ℝ) := ∑ S, clockWeight w S t * (-T S t * E S t +
    ∑ i ∈ S, dw i t * T (S.erase i) t)
  let C (t : ℝ) := ∑ i, c i t
  have hB0 : 0 < B t :=
    Finset.prod_pos (fun i _ => hφ0 i)
  have hquot :
      HasDerivAt (fun t => F t / B t) ((dF t * B t - F t * (C t*B t)) / B t^2) t := by
    exact (clockPartition_derivative (fun i => dw i t) hw
      (fun S => E S t) hT).div (clock_normalizer_derivative hφ) hB0.ne'
  refine ⟨_,?_,hquot⟩
  apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
  have hb : dF t ≤ C t * F t :=
    clockPartition_bound (fun i => dw i t) (fun i => c i t) (fun S => E S t)
      (fun S i => P S i t) (fun S i => cost S i t) hw0 hT0 hpair hE hslope
  have hm := mul_le_mul_of_nonneg_right hb hB0.le
  nlinarith only [hm]

#print axioms clockPartition_local
end PlatypusV2.M4SlackClock

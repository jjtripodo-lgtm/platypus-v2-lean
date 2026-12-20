module
public import PlatypusV2.M4ClockPoint
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section

namespace PlatypusV2.M4SlackClock
open HeterogeneousPlatypus Finset Set Filter
open scoped Topology
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A single exceptional site's defect can be paid once by damping all
thermal branches. No count of subsets, sites or occurrence probabilities
enters its exponent. -/
theorem single_defect_finite_clock_antitone
    (q : ι) (w φ dw c : ι → ℝ → ℝ) (T E : Finset ι → ℝ → ℝ)
    (P cost : Finset ι → ι → ℝ → ℝ) (eps J : ℝ → ℝ)
    (hw : ∀ t ∈ Ioo (0:ℝ) 1, ∀ i, HasDerivAt (w i) (dw i t) t)
    (hw0 : ∀ t ∈ Ioo (0:ℝ) 1, ∀ i, 0 ≤ w i t)
    (hφ : ∀ t ∈ Ioo (0:ℝ) 1, ∀ i, HasDerivAt (φ i) (c i t * φ i t) t)
    (hφ0 : ∀ t ∈ Ioo (0:ℝ) 1, ∀ i, 0 < φ i t)
    (hT : ∀ t ∈ Ioo (0:ℝ) 1, ∀ S, HasDerivAt (T S) (-T S t * E S t) t)
    (hT0 : ∀ t ∈ Ioo (0:ℝ) 1, ∀ S, 0 ≤ T S t)
    (hpair : ∀ t ∈ Ioo (0:ℝ) 1, ∀ S i, i ∈ S → T (S.erase i) t = T S t * P S i t)
    (hE : ∀ t ∈ Ioo (0:ℝ) 1, ∀ S, (∑ i ∈ S, cost S i t) ≤ E S t)
    (hslope : ∀ t ∈ Ioo (0:ℝ) 1, ∀ S i, i ∈ S →
      (dw i t - c i t*w i t)*P S i t - cost S i t ≤ c i t + (if i=q then eps t else 0))
    (heps : ∀ t ∈ Ioo (0:ℝ) 1, 0 ≤ eps t)
    (K : Finset ℝ) (hJcont : ContinuousOn J (Ioo (0:ℝ) 1))
    (hJ : ∀ t ∈ Ioo (0:ℝ) 1, t ∉ K → HasDerivAt J (eps t) t) :
    AntitoneOn (fun t => Real.exp (-J t) * clockPartition w T t / (∏ i, φ i t))
      (Ioo (0:ℝ) 1) := by
  let T' : Finset ι → ℝ → ℝ := fun S t => Real.exp (-J t) * T S t
  let E' : Finset ι → ℝ → ℝ := fun S t => E S t + eps t
  let cost' : Finset ι → ι → ℝ → ℝ := fun S i t => cost S i t + (if i=q then eps t else 0)
  have htDer (t) (ht : t ∈ Ioo (0:ℝ) 1) (htK : t ∉ K) (S : Finset ι) :
      HasDerivAt (T' S) (-T' S t * E' S t) t := by
    have hh := (((hJ t ht htK).neg).exp).mul (hT t ht S)
    convert hh using 1
    unfold T' E'
    simp only [Pi.neg_apply]
    ring
  have hpair' (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) (S : Finset ι) (i : ι) (hi : i ∈ S) : T' (S.erase i) t = T' S t * P S i t := by
    unfold T'
    rw [hpair t ht S i hi]
    ring
  have hE' (t) (ht : t ∈ Ioo (0:ℝ) 1) (S : Finset ι) :
      (∑ i ∈ S, cost' S i t) ≤ E' S t := by
    have ha : (∑ i ∈ S, if i=q then eps t else 0) ≤ eps t := by
      rw [Finset.sum_ite_eq']
      split_ifs
      · exact le_rfl
      · exact heps t ht
    unfold cost' E'
    rw [sum_add_distrib]
    linarith [hE t ht S]
  have hSlope' (t) (ht : t ∈ Ioo (0:ℝ) 1) (S i) (hi : i ∈ S) :
      (dw i t - c i t*w i t)*P S i t - cost' S i t ≤ c i t := by
    unfold cost'
    linarith [hslope t ht S i hi]
  have he (t : ℝ) : clockPartition w T' t = Real.exp (-J t) * clockPartition w T t := by
    unfold clockPartition T'
    rw [mul_sum]
    apply sum_congr rfl
    intro S _
    ring
  intro x hx y hy hxy
  apply finite_corner_decrease K _ hxy
  · apply ContinuousOn.mono _ (Icc_subset_Ioo hx.1 hy.2)
    intro t ht
    have hc := (clockPartition_derivative (fun i => dw i t) (hw t ht)
      (fun S => E S t) (hT t ht)).continuousAt.continuousWithinAt (s := Set.Ioo (0:ℝ) 1)
    have hnorm := (clock_normalizer_derivative (hφ t ht)).continuousAt.continuousWithinAt (s := Set.Ioo (0:ℝ) 1)
    have hp : (∏ i, φ i t) ≠ 0 := (Finset.prod_pos (fun i _ => hφ0 t ht i)).ne'
    have hJexp := Real.continuous_exp.continuousAt.comp_continuousWithinAt (hJcont t ht).neg
    exact (hJexp.mul hc).div hnorm hp
  · intro t ht htK
    have hti : t ∈ Ioo (0:ℝ) 1 := ⟨hx.1.trans ht.1,ht.2.trans hy.2⟩
    have hh := clockPartition_local w φ dw c T' E' P cost' t
      (hw t hti) (hw0 t hti) (hφ t hti) (hφ0 t hti) (htDer t hti htK)
      (fun S => mul_nonneg (Real.exp_pos _).le (hT0 t hti S)) (hpair' t hti)
      (hE' t hti) (hSlope' t hti)
    simpa only [he] using hh

theorem single_defect_finite_clock_endpoint
    (q : ι) (w φ dw c : ι → ℝ → ℝ) (T E : Finset ι → ℝ → ℝ)
    (P cost : Finset ι → ι → ℝ → ℝ) (eps J : ℝ → ℝ)
    (w₁ φ₀ φ₁ : ι → ℝ) (T₀ T₁ : Finset ι → ℝ) (B : ℝ)
    (hw : ∀ t ∈ Ioo (0:ℝ) 1, ∀ i, HasDerivAt (w i) (dw i t) t)
    (hw0 : ∀ t ∈ Ioo (0:ℝ) 1, ∀ i, 0 ≤ w i t)
    (hφ : ∀ t ∈ Ioo (0:ℝ) 1, ∀ i, HasDerivAt (φ i) (c i t * φ i t) t)
    (hφ0 : ∀ t ∈ Ioo (0:ℝ) 1, ∀ i, 0 < φ i t)
    (hT : ∀ t ∈ Ioo (0:ℝ) 1, ∀ S, HasDerivAt (T S) (-T S t * E S t) t)
    (hT0 : ∀ t ∈ Ioo (0:ℝ) 1, ∀ S, 0 ≤ T S t)
    (hpair : ∀ t ∈ Ioo (0:ℝ) 1, ∀ S i, i ∈ S → T (S.erase i) t = T S t * P S i t)
    (hE : ∀ t ∈ Ioo (0:ℝ) 1, ∀ S, (∑ i ∈ S, cost S i t) ≤ E S t)
    (hslope : ∀ t ∈ Ioo (0:ℝ) 1, ∀ S i, i ∈ S →
      (dw i t - c i t*w i t)*P S i t - cost S i t ≤ c i t + (if i=q then eps t else 0))
    (heps : ∀ t ∈ Ioo (0:ℝ) 1, 0 ≤ eps t)
    (K : Finset ℝ) (hJcont : ContinuousOn J (Ioo (0:ℝ) 1))
    (hJ : ∀ t ∈ Ioo (0:ℝ) 1, t ∉ K → HasDerivAt J (eps t) t)
    (hW₀ : ∀ i, Tendsto (w i) (𝓝[>] (0:ℝ)) (𝓝 0))
    (hW₁ : ∀ i, Tendsto (w i) (𝓝[<] (1:ℝ)) (𝓝 (w₁ i)))
    (hφ₀ : ∀ i, Tendsto (φ i) (𝓝[>] (0:ℝ)) (𝓝 (φ₀ i)))
    (hφ₁ : ∀ i, Tendsto (φ i) (𝓝[<] (1:ℝ)) (𝓝 (φ₁ i)))
    (hP₀ : ∀ i, 0 < φ₀ i) (hP₁ : ∀ i, 0 < φ₁ i)
    (hT₀ : ∀ S, Tendsto (T S) (𝓝[>] (0:ℝ)) (𝓝 (T₀ S)))
    (hT₁ : ∀ S, Tendsto (T S) (𝓝[<] (1:ℝ)) (𝓝 (T₁ S)))
    (hJ₀ : Tendsto J (𝓝[>] (0:ℝ)) (𝓝 0))
    (hJ₁ : Tendsto J (𝓝[<] (1:ℝ)) (𝓝 B)) :
    (∑ S, (∏ i ∈ Finset.univ \ S,w₁ i) * T₁ S) ≤
      Real.exp B * T₀ Finset.univ * ∏ i, (φ₁ i/φ₀ i) := by
  let A := ∑ S, (∏ i ∈ Finset.univ \ S,w₁ i) * T₁ S
  have hD₀ : 0 < ∏ i, φ₀ i := prod_pos (fun i _ => hP₀ i)
  have hD₁ : 0 < ∏ i, φ₁ i := prod_pos (fun i _ => hP₁ i)
  have hstart := clockPartition_tendsto hW₀ hT₀
  rw [clockPartition_zero_sum] at hstart
  have hend : Tendsto (clockPartition w T) (𝓝[<] (1:ℝ)) (𝓝 A) :=
    clockPartition_tendsto hW₁ hT₁
  have he₀ := Real.continuous_exp.continuousAt.tendsto.comp hJ₀.neg
  simp only [neg_zero,Real.exp_zero] at he₀
  have he₁ := Real.continuous_exp.continuousAt.tendsto.comp hJ₁.neg
  have hL := (he₀.mul hstart).div (tendsto_finsetProd _ (fun i _ => hφ₀ i)) hD₀.ne'
  have hR := (he₁.mul hend).div (tendsto_finsetProd _ (fun i _ => hφ₁ i)) hD₁.ne'
  have h := end_order_antitone (single_defect_finite_clock_antitone q w φ dw c T E P cost eps J
    hw hw0 hφ hφ0 hT hT0 hpair hE hslope heps K hJcont hJ) hL hR
  rw [one_mul] at h
  have hh := (div_le_div_iff₀ hD₁ hD₀).mp h
  rw [Real.exp_neg] at hh
  rw [Finset.prod_div_distrib,←mul_div_assoc]
  apply (le_div_iff₀ hD₀).mpr
  have hm := mul_le_mul_of_nonneg_left hh (Real.exp_pos B).le
  rw [← mul_assoc,← mul_assoc, mul_inv_cancel₀ (Real.exp_ne_zero B),one_mul] at hm
  simpa only [div_eq_mul_inv,mul_assoc] using (show A*(∏ i, φ₀ i) ≤
    Real.exp B * (T₀ univ * (∏ i, φ₁ i)) from hm)

#print axioms single_defect_finite_clock_endpoint
end PlatypusV2.M4SlackClock

module
public import PlatypusV2.M4NativeMixedConverse
public import PlatypusV2.M4StepMixedBound
public import PhysicalBiasedCoherentUpper

@[expose] public section

namespace PlatypusV2.M4NativeMixedPinch
open Finset Set Matrix HeterogeneousPlatypus PlanePhysicalPinch
open M4ExplicitClock M4SlackClock
open scoped ComplexOrder

/-- The physical one-M4/heterogeneous-qubit near-additivity bound for
interior qubit resets conditional only on the scalar interval majorant.
The scalar one-use qubit factors are declared as maxima, not relaxed. -/
theorem physical_mixed_nearadd_upper
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {s : ℝ} (hs : 1 < s) (he : s^3=s^2+1)
    (u v cap : κ → ℝ) (hu : ∀ i, 0 ≤ u i)
    (huv : ∀ i, u i ≤ v i) (hv : ∀ i, v i ≤ 1) (hc : ∀ i, 0 ≤ cap i)
    (hcap : ∀ t ∈ Set.Ioo (0:ℝ) 1, ∀ z ≥ 0,
      M4ActualGrid.F.real t z (Real.log s) ≤ stepRate u v cap t)
    (p x : ι → ℝ) (hp : ∀ i, p i ∈ Set.Ico (1/2) 1)
    (hx : ∀ i, x i ∈ Set.Icc (0:ℝ) 1)
    (hxopt : ∀ i t, t ∈ Set.Icc (0:ℝ) 1 →
      t + Real.exp (Real.binEntropy (p i))*beadPower (p i) 1 t ≤
      x i + Real.exp (Real.binEntropy (p i))*beadPower (p i) 1 (x i))
    (ρ : Matrix (InMixed ι) (InMixed ι) ℂ) (hρ : ρ.PosSemidef) (hρ1 : ρ.trace=1) :
    coherent (reset p) ρ hρ ≤ (∑ i, cap i*(v i-u i)) + Real.log s +
      ∑ i, Real.log (x i+Real.exp (Real.binEntropy (p i))*beadPower (p i) 1 (x i)) := by
  let d i := Real.exp (Real.binEntropy (p i))
  let B := ∑ i, cap i*(v i-u i)
  let L i := x i+d i*beadPower (p i) 1 (x i)
  have hp' (i) : p i ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith [(hp i).1],(hp i).2.le⟩
  have ht := fun {H} hH => plastic_step_mixed_matrix_bound hs he u v cap hu huv hv hc hcap
    p d (H := H) hH hp (fun _ => Real.exp_pos _)
  have hpos (i) : 0 < L i := by
    have h := hxopt i (1/2) (by norm_num)
    exact (show 0 < (1/2:ℝ)+d i*beadPower (p i) 1 (1/2) by
      apply add_pos_of_pos_of_nonneg (by norm_num)
      unfold beadPower d
      positivity).trans_le h
  have hmain := physical_mixed_nats_upper p hp' ρ hρ hρ1
    (C := Real.exp B * s * ∏ i, L i) (by
      intro H hH
      obtain ⟨y,hy,hyopt,hbound⟩ := ht hH
      have heL (i : ι) : y i+d i*beadPower (p i) 1 (y i) = L i := by
        apply le_antisymm
        · exact hxopt i (y i) ⟨by linarith [(hp i).1,(hy i).1],(hy i).2.le⟩
        · exact hyopt i (x i) (hx i)
      simp_rw [heL] at hbound
      convert hbound using 1
      ring)
  have hs0 : 0 < s := by linarith
  rw [Real.log_mul (mul_pos (Real.exp_pos B) hs0).ne'
    (prod_pos (fun i _ => hpos i)).ne',Real.log_mul (Real.exp_ne_zero _) hs0.ne',
    Real.log_exp,Real.log_prod (fun i _ => (hpos i).ne')] at hmain
  exact hmain

theorem physical_mixed_nearadd_uniform
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {s : ℝ} (hs : 1 < s) (he : s^3=s^2+1)
    (u v cap : κ → ℝ) (hu : ∀ i, 0 ≤ u i)
    (huv : ∀ i, u i ≤ v i) (hv : ∀ i, v i ≤ 1) (hc : ∀ i, 0 ≤ cap i)
    (hcap : ∀ t ∈ Set.Ioo (0:ℝ) 1, ∀ z ≥ 0,
      M4ActualGrid.F.real t z (Real.log s) ≤ stepRate u v cap t)
    (p : ι → ℝ) (hp : ∀ i, p i ∈ Set.Ico (1/2) 1) :
    ∃ x : ι → ℝ, (∀ i, x i ∈ Set.Ioo (p i) 1) ∧
      (∀ i t, t ∈ Set.Icc (0:ℝ) 1 →
        t + Real.exp (Real.binEntropy (p i))*beadPower (p i) 1 t ≤
        x i + Real.exp (Real.binEntropy (p i))*beadPower (p i) 1 (x i)) ∧
      ∀ (ρ : Matrix (InMixed ι) (InMixed ι) ℂ) (hρ : ρ.PosSemidef), ρ.trace=1 →
      coherent (reset p) ρ hρ ≤ (∑ i, cap i*(v i-u i)) + Real.log s +
        ∑ i, Real.log (x i+Real.exp (Real.binEntropy (p i))*beadPower (p i) 1 (x i)) := by
  obtain ⟨x,hx,_,_,hxopt⟩ := HeterogeneousPlatypus.chosen_bias_optimizerHet p hp
  refine ⟨x,hx,hxopt,fun ρ hρ hρ1 => ?_⟩
  exact physical_mixed_nearadd_upper hs he u v cap hu huv hv hc hcap p x hp
    (fun i => ⟨by linarith [(hp i).1,(hx i).1],(hx i).2.le⟩) hxopt ρ hρ hρ1

#print axioms physical_mixed_nearadd_uniform
#print axioms physical_mixed_nearadd_upper
end PlatypusV2.M4NativeMixedPinch

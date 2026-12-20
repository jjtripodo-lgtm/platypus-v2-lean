module
public import PlatypusV2.M4BornAlignment
public import PhysicalHeterogeneousTensorEntropy

@[expose] public section
namespace PlatypusV2.M4EntropyStep
open Matrix PlatypusV2.M4PhysicalConditionals PlatypusV2.M4PhysicalGibbs
open PlatypusTraceExpVariational PlatypusSurvivingBlocks PlatypusPauliBlocks PlatypusInertiaResolvent
open PlatypusGibbsDensity PlatypusGibbsMarginal PlatypusOneSiteBudget PlatypusEntropyShape
open HeterogeneousPlatypus
open scoped ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- Unlike the Part I existential budget, the removed-site budget here holds
for every already balanced basis. Thus it does not select an axis conflicting
with the retained-qutrit equalizer. -/
theorem arbitrary_balanced_basis_removed_budget
    {B : Matrix (ι × Bool) (ι × Bool) ℂ} (hB : B.PosDef) (ht : B.trace = 1)
    (hhalf : ∀ b, (siteBlocks B b).trace.re = 1/2)
    {p : ℝ} (hp : 1/2 ≤ p) (hp1 : p < 1) :
    ∃ x : ℝ, p ≤ x ∧ x < 1 ∧
      biasedGeom p hB ≤ x^p*(1-x)^(1-p) ∧
      let hR := fun b => smul_hermitian (siteBlocks_hermitian hB.isHermitian b) 2
      Real.binEntropy x ≤ matEntropy hB.isHermitian -
        (matEntropy (hR false) + matEntropy (hR true))/2 := by
  let hR := fun b => smul_hermitian (siteBlocks_hermitian hB.isHermitian b) 2
  let Δ := matEntropy hB.isHermitian - (matEntropy (hR false) + matEntropy (hR true))/2
  have hsmall : cost (siteGeom hB.isHermitian) ≤ Δ := local_entropy_budget hB ht hhalf
  have hlarge : Δ ≤ matEntropy (marginalSite_posDef B hB).isHermitian :=
    entropyDrop_le_marginal B hB ht hhalf
  have hm : (marginalSite B).trace = 1 := (marginalSite_trace B).trans ht
  obtain ⟨ell,hell,hell1,hentr,hdiag⟩ :=
    qubit_entropy_and_diagonal_cap (marginalSite B) (marginalSite_posDef B hB) hm
  rw [hentr] at hlarge
  obtain ⟨x,hx,hx1,hxe,hG,hcost⟩ := scalar_entropy_transport_coordinate
    (z_positive (siteLogAvg_herm hB.isHermitian)) (siteGeom_half_of_density hB ht)
    hell hell1 hsmall hlarge
  by_cases hpx : p ≤ x
  · exact ⟨x,hpx,hx1,
      physical_biased_gibbs_bound hp hp1.le (by linarith) hx1 B hB hG.le
        ((hdiag false).trans hxe),hcost⟩
  · refine ⟨p,le_rfl,hp1,biased_gibbs_domain hB ht (by linarith) hp1,?_⟩
    exact (Real.binEntropy_strictAntiOn.antitoneOn
      (show x ∈ Set.Icc (2⁻¹ : ℝ) 1 from ⟨by simpa only [one_div] using hx,hx1.le⟩)
      (show p ∈ Set.Icc (2⁻¹ : ℝ) 1 from ⟨by simpa only [one_div] using hp,hp1.le⟩)
      (le_of_lt (lt_of_not_ge hpx))).trans hcost

/-- Physically instantiated entropy induction step. The unbiased/equalized
axis is obtained internally. The named deficit and two retention inequalities
are required for every eligible physical axis; branch entropy hypotheses
represent the previous induction level. -/
theorem retained_qutrit_conditional_entropy_step
    {ρ : Matrix ((ι × Fin 3) × Fin 2) ((ι × Fin 3) × Fin 2) ℂ}
    (hρ : ρ.PosDef) (ht : ρ.trace = 1) {d : ℝ}
    (gRetained : ℝ) {fQ : ℝ → ℝ} (hf : Monotone fQ)
    (remaining : ℝ) (branchRemaining : Bloch → ℝ)
    (budget : ∀ v : Bloch, ‖v‖ = 1 → inner ℝ (marginalBloch ρ) v = 0 →
      d ≤ matEntropy hρ.isHermitian -
        (matEntropy (normalizedConditional_posDef hρ v).isHermitian +
         matEntropy (normalizedConditional_posDef hρ (-v)).isHermitian)/2)
    (surviveQ : ∀ v : Bloch, ‖v‖ = 1 → inner ℝ (marginalBloch ρ) v = 0 →
      gRetained ≤ (physicalGibbs (normalizedConditional ρ v) +
        physicalGibbs (normalizedConditional ρ (-v)))/2)
    (surviveRest : ∀ v : Bloch, ‖v‖ = 1 → inner ℝ (marginalBloch ρ) v = 0 →
      remaining ≤ (branchRemaining v + branchRemaining (-v))/2)
    (induction : ∀ v : Bloch, ‖v‖ = 1 → inner ℝ (marginalBloch ρ) v = 0 →
      fQ (physicalGibbs (normalizedConditional ρ v)) + branchRemaining v ≤
        matEntropy (normalizedConditional_posDef hρ v).isHermitian) :
    d + fQ gRetained + remaining ≤ matEntropy hρ.isHermitian := by
  obtain ⟨v,hv,hu,_,_,hE⟩ := physical_unbiased_equalization hρ ht
  have hv' : ‖-v‖ = 1 := by simpa only [norm_neg] using hv
  have hu' : inner ℝ (marginalBloch ρ) (-v) = 0 := by rw [inner_neg_right,hu,neg_zero]
  have hq := surviveQ v hv hu
  rw [← hE, ← two_mul, mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] at hq
  have hfq := hf hq
  have i₁ := induction v hv hu
  have i₂ := induction (-v) hv' hu'
  rw [← hE] at i₂
  linarith [budget v hv hu, surviveRest v hv hu]

#print axioms retained_qutrit_conditional_entropy_step
#print axioms arbitrary_balanced_basis_removed_budget
end PlatypusV2.M4EntropyStep

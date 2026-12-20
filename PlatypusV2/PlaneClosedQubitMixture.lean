module
public import PlatypusV2.PlaneWeightedQubit
public import PlatypusProductLawAlignment

@[expose] public section

namespace HeterogeneousPlatypus
open Matrix Finset Set Filter PlatypusSectorAverage PlatypusTraceExpVariational
open PlatypusV2.PlaneConcavity
open PlatypusConcreteBudget PlatypusProductEntropy PlatypusDiagonalFunctional
open scoped Topology ComplexOrder
variable {I : Type*} [Fintype I] [DecidableEq I]

noncomputable def arbitrarySectorMixture (p : I → ℝ) (m : Finset I → ℝ)
    (ω : ∀ S : Finset I, Matrix (Spin S) (Spin S) ℂ) :
    Matrix (Spin (Finset.univ : Finset I)) (Spin (Finset.univ : Finset I)) ℂ :=
  ∑ S : Finset I, (m S : ℂ) • weightedLiftHet p (Finset.subset_univ S : S ⊆ (Finset.univ : Finset I)) (ω S)

theorem arbitrarySectorMixture_psd (p : I → ℝ) (hp : ∀ i, p i ∈ Icc (0:ℝ) 1)
    (m : Finset I → ℝ) (hm : ∀ S, 0 ≤ m S)
    (ω : ∀ S : Finset I, Matrix (Spin S) (Spin S) ℂ) (hω : ∀ S, (ω S).PosSemidef) :
    (arbitrarySectorMixture p m ω).PosSemidef := by
  apply Matrix.posSemidef_sum _
  intro S _
  exact (weightedLift_psd_alignment p hp S (hω S)).smul (by exact_mod_cast hm S)

theorem arbitrarySectorMixture_trace (p : I → ℝ) (m : Finset I → ℝ) (hm1 : ∑ S, m S = 1)
    (ω : ∀ S : Finset I, Matrix (Spin S) (Spin S) ℂ) (hω1 : ∀ S, (ω S).trace = 1) :
    (arbitrarySectorMixture p m ω).trace = 1 := by
  unfold arbitrarySectorMixture
  rw [Matrix.trace_sum]
  simp only [Matrix.trace_smul, smul_eq_mul, weightedLift_trace_alignment, hω1, mul_one,
    ← Complex.ofReal_sum, hm1, Complex.ofReal_one]

theorem arbitrarySectorMixture_pair (p : I → ℝ) (m : Finset I → ℝ)
    (ω : ∀ S : Finset I, Matrix (Spin S) (Spin S) ℂ)
    (H : Matrix (Spin (Finset.univ : Finset I)) (Spin (Finset.univ : Finset I)) ℂ) :
    ((arbitrarySectorMixture p m ω)*H).trace.re =
      ∑ S, m S * (ω S * biasedSectorAverage p (S := S) H).trace.re := by
  unfold arbitrarySectorMixture
  rw [Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro S _
  rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul, weightedLift_pairHet]

theorem arbitrarySectorMixture_continuous (m : Finset I → ℝ)
    (ω : ∀ S : Finset I, Matrix (Spin S) (Spin S) ℂ) :
    Continuous (fun p : I → ℝ => arbitrarySectorMixture p m ω) := by
  apply continuous_pi; intro e
  apply continuous_pi; intro f
  simp only [arbitrarySectorMixture, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, weightedLift_entryHet]
  apply continuous_finsetSum
  intro S _
  apply Continuous.const_mul
  split
  · apply Continuous.mul _ continuous_const
    unfold spinMass
    apply continuous_finsetProd
    intro i _
    unfold spinProb
    cases restriction (S := Finset.univ \ S) e i <;> simp only [Bool.false_eq_true, ite_false, ite_true]
    · exact Complex.continuous_ofReal.comp (continuous_apply i.1)
    · exact Complex.continuous_ofReal.comp (continuous_const.sub (continuous_apply i.1))
  · exact continuous_const

/-- Actual finite correlated qubit-sector mixture; both reset endpoints
and deterministic activities are covered. -/
theorem plane_actual_qubit_mixture_closed
    (p : I → ℝ) (hp : ∀ i, p i ∈ Icc (1/2:ℝ) 1)
    (m : Finset I → ℝ) (hm : ∀ S, 0 ≤ m S) (hm1 : ∑ S, m S = 1)
    (ω : ∀ S : Finset I, Matrix (Spin S) (Spin S) ℂ)
    (hω : ∀ S, (ω S).PosSemidef) (hω1 : ∀ S, (ω S).trace = 1) :
    (∑ S : Finset I, m S*((∑ i ∈ Finset.univ \ S, Real.binEntropy (p i)) - Real.log (m S))) -
      entropyCFC (arbitrarySectorMixture p m ω) ≤
      ∑ i, J (1-p i) (Real.binEntropy (p i)) (inactiveMass m i) := by
  let D : Set (I → ℝ) := {q | ∀ i, q i ∈ Icc (0:ℝ) 1}
  let B := alignmentPath p
  have hB : Continuous B := alignmentPath_continuous p
  have hB1 : B 1 = p := alignmentPath_one p
  have hpD : p ∈ D := fun i => ⟨by linarith [(hp i).1],(hp i).2⟩
  have hevent : ∀ᶠ t in 𝓝[<] (1:ℝ), t ∈ Ioo (0:ℝ) 1 := by
    filter_upwards [self_mem_nhdsWithin,(eventually_gt_nhds (by norm_num : (0:ℝ)<1)).filter_mono
      (show 𝓝[<] (1:ℝ) ≤ 𝓝 (1:ℝ) from nhdsWithin_le_nhds)] with t ht hₜ
    exact ⟨hₜ,ht⟩
  have hBt : Tendsto B (𝓝[<] (1:ℝ)) (𝓝[D] p) := by
    rw [tendsto_nhdsWithin_iff]
    have ht : Tendsto B (𝓝 (1:ℝ)) (𝓝 (B 1)) := hB.continuousAt.tendsto
    rw [hB1] at ht
    refine ⟨ht.mono_left nhdsWithin_le_nhds,?_⟩
    filter_upwards [hevent] with t ht
    have htp := alignmentPath_Ico hp ht
    exact fun i => ⟨by linarith [(htp i).1],(htp i).2.le⟩
  let E (q : I → ℝ) := entropyCFC (arbitrarySectorMixture q m ω)
  have hE : ContinuousOn E D := by
    apply entropyCFC_cont_densityHet.comp (arbitrarySectorMixture_continuous m ω).continuousOn
    intro q hq
    exact ⟨arbitrarySectorMixture_psd q hq m hm ω hω, arbitrarySectorMixture_trace q m hm1 ω hω1⟩
  let V (q : I → ℝ) := ∑ S : Finset I, m S*((∑ i ∈ Finset.univ \ S, Real.binEntropy (q i)) - Real.log (m S))
  have hV : Continuous V := by
    unfold V
    apply continuous_finsetSum
    intro S _
    apply Continuous.const_mul
    apply Continuous.sub _ continuous_const
    exact continuous_finsetSum _ (fun i _ => Real.binEntropy_continuous.comp (continuous_apply i))
  let R (q : I → ℝ) := ∑ i, J (1-q i) (Real.binEntropy (q i)) (inactiveMass m i)
  have hR : Continuous R := by
    unfold R J
    apply continuous_finsetSum
    intro i _
    have hq : Continuous (fun q : I → ℝ => q i) := continuous_apply i
    exact (continuous_const.add ((Real.binEntropy_continuous.comp hq).const_mul _)).sub
      (Real.binEntropy_continuous.comp ((continuous_const.sub hq).mul continuous_const))
  have hl : Tendsto ((V-E) ∘ B) (𝓝[<] (1:ℝ)) (𝓝 ((V-E) p)) :=
    Tendsto.comp ((hV.continuousOn.sub hE) p hpD).tendsto hBt
  have hr : Tendsto (R ∘ B) (𝓝[<] (1:ℝ)) (𝓝 (R p)) :=
    Tendsto.comp (hR.continuousOn p hpD).tendsto hBt
  apply le_of_tendsto_of_tendsto hl hr
  filter_upwards [hevent] with t ht
  let q := B t
  have hq := alignmentPath_Ico hp ht
  have hη := arbitrarySectorMixture_psd q
    (fun i => ⟨by linarith [(hq i).1],(hq i).2.le⟩) m hm ω hω
  have hη1 : (arbitrarySectorMixture q m ω).trace.re = 1 := by
    rw [arbitrarySectorMixture_trace q m hm1 ω hω1, Complex.one_re]
  have hv := plane_qubit_ensemble_J q hq m hm hm1 ω hω
    (fun S => by rw [hω1,Complex.one_re]) hη hη1 (arbitrarySectorMixture_pair q m ω)
  rw [matEntropy_eq_entropyCFC] at hv
  exact hv

#print axioms arbitrarySectorMixture_pair
#print axioms arbitrarySectorMixture_trace
#print axioms plane_actual_qubit_mixture_closed
end HeterogeneousPlatypus

module
public import PlatypusV2.PlaneClosedWeight
public import BiasedErasureEnsembleConverse

@[expose] public section

namespace HeterogeneousPlatypus
open Matrix Finset
open scoped ComplexOrder
open PlatypusSectorAverage PlatypusMatrixLogWeights
open PlatypusTraceExpVariational PlatypusSmoothEnvironment PlatypusOptimizerSpectrum
open PlatypusSectorConverse
open PlatypusV2.PlaneConcavity PlatypusV2.PlaneClosedWeight PlatypusV2.PlaneCalibration

variable {I : Type*} [Fintype I] [DecidableEq I]

noncomputable def inactiveMass (m : Finset I → ℝ) (i : I) : ℝ :=
  ∑ S : Finset I, if i ∈ S then 0 else m S

theorem inactive_linear (m : Finset I → ℝ) (r : I → ℝ) :
    (∑ S : Finset I, m S * ∑ i ∈ Finset.univ \ S, r i) = ∑ i, inactiveMass m i * r i := by
  classical
  simp_rw [Finset.sdiff_eq_filter,Finset.sum_filter,Finset.mul_sum,mul_ite,mul_zero]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp only [inactiveMass,Finset.sum_mul,ite_mul,zero_mul]
  apply Finset.sum_congr rfl
  intro S _
  by_cases h : i ∈ S <;> simp [h]

/-- Weighted ensemble dual, using the actual inherited matrix interpolation
and smooth Gibbs witness. The supplied hpair is an explicit environment
lift identity, not an entropy bound. -/
theorem plane_weighted_ensemble_dual
    (p : I → ℝ) (hp : ∀ i, p i ∈ Set.Ico (1/2) 1)
    (m : Finset I → ℝ) (hm : ∀ S, 0 ≤ m S) (hm1 : ∑ S, m S = 1)
    (ω : ∀ S : Finset I, Matrix (Spin S) (Spin S) ℂ)
    (hω : ∀ S, (ω S).PosSemidef) (hω1 : ∀ S, (ω S).trace.re = 1)
    {η : Matrix (Spin (Finset.univ : Finset I)) (Spin Finset.univ) ℂ}
    (hη : η.PosSemidef) (hη1 : η.trace.re = 1)
    (hpair : ∀ H : Matrix (Spin (Finset.univ : Finset I)) (Spin Finset.univ) ℂ,
      (η*H).trace.re = ∑ S, m S * (ω S * biasedSectorAverage p (S := S) H).trace.re)
    (d C : I → ℝ) (hd : ∀ i, 0 < d i) (hC : ∀ i, 0 < C i)
    (hcap : ∀ i u, u ∈ Set.Icc (p i) 1 → u+d i*bead (p i) u ≤ C i) :
    (∑ S : Finset I, m S*((∑ i ∈ Finset.univ \ S, Real.log (d i)) - Real.log (m S))) -
      matEntropy hη.isHermitian ≤ ∑ i, Real.log (C i) := by
  apply le_of_forall_pos_le_add
  intro δ hδ
  obtain ⟨H,hH,hHtr,hSmooth⟩ := matrix_smooth_witness hη hη1 hδ
  rw [hpair H] at hSmooth
  let a (S : Finset I) := (∑ i ∈ Finset.univ \ S, Real.log (d i)) +
    maxEigHet (biasedSectorAverage_herm p (S := S) hH)
  have hsum := finite_logsum m a hm hm1
  have hbound : (∑ S : Finset I, m S*((∑ i ∈ Finset.univ \ S, Real.log (d i)) - Real.log (m S))) +
      (∑ S, m S * (ω S * biasedSectorAverage p (S := S) H).trace.re) ≤
        ∑ S, m S*(a S-Real.log (m S)) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro S _
    have h := mul_le_mul_of_nonneg_left
      (trace_energy_le_max (hω S) (hω1 S) (biasedSectorAverage_herm p (S := S) hH)) (hm S)
    change m S * (ω S * biasedSectorAverage p (S := S) H).trace.re ≤
      m S*maxEigHet (biasedSectorAverage_herm p (S := S) hH) at h
    unfold a
    linarith only [h]
  obtain ⟨y,hy,_,hybound⟩ := heterogeneous_weighted_matrix_tensor_bound p d hH hp hd
  rw [hHtr,one_mul] at hybound
  have he : (∑ S : Finset I, Real.exp (a S)) =
      ∑ S : Finset I, (∏ i ∈ Finset.univ \ S, d i) *
        Real.exp (maxEigHet (biasedSectorAverage_herm p (S := S) hH)) := by
    apply Finset.sum_congr rfl
    intro S _
    unfold a
    rw [Real.exp_add, Real.exp_sum]
    simp_rw [Real.exp_log (hd _)]
  have hprod : (∏ i, (y i + d i * beadPower (p i) 1 (y i))) ≤ ∏ i, C i := by
    apply Finset.prod_le_prod₀
    · intro i _
      have hy₀ : 0 ≤ y i := by linarith [(hy i).1, (hp i).1]
      have hy₁ : 0 ≤ 1-y i := sub_nonneg.mpr (hy i).2.le
      unfold beadPower
      exact add_nonneg hy₀ (mul_nonneg (hd i).le
        (mul_nonneg (Real.rpow_nonneg hy₀ _) (Real.rpow_nonneg hy₁ _)))
    · intro i _
      simpa [beadPower,bead] using hcap i (y i) ⟨(hy i).1.le,(hy i).2.le⟩
  have hz : 0 < ∑ S : Finset I, Real.exp (a S) :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  have hf := Real.log_le_log hz ((he.trans_le hybound).trans hprod)
  rw [Real.log_prod (fun i _ => (hC i).ne')] at hf
  linarith only [hSmooth,hbound,hsum,hf]

theorem plane_qubit_ensemble_J
    (p : I → ℝ) (hp : ∀ i, p i ∈ Set.Ico (1/2) 1)
    (m : Finset I → ℝ) (hm : ∀ S, 0 ≤ m S) (hm1 : ∑ S, m S = 1)
    (ω : ∀ S : Finset I, Matrix (Spin S) (Spin S) ℂ)
    (hω : ∀ S, (ω S).PosSemidef) (hω1 : ∀ S, (ω S).trace.re = 1)
    {η : Matrix (Spin (Finset.univ : Finset I)) (Spin Finset.univ) ℂ}
    (hη : η.PosSemidef) (hη1 : η.trace.re = 1)
    (hpair : ∀ H : Matrix (Spin (Finset.univ : Finset I)) (Spin Finset.univ) ℂ,
      (η*H).trace.re = ∑ S, m S * (ω S * biasedSectorAverage p (S := S) H).trace.re) :
    (∑ S : Finset I, m S*((∑ i ∈ Finset.univ \ S, Real.binEntropy (p i)) - Real.log (m S))) -
      matEntropy hη.isHermitian ≤ ∑ i, J (1-p i) (Real.binEntropy (p i)) (inactiveMass m i) := by
  have ha i : inactiveMass m i ∈ Set.Icc 0 1 := by
    unfold inactiveMass
    refine ⟨Finset.sum_nonneg (fun S _ => by split <;> simp [hm]),?_⟩
    rw [←hm1]
    exact Finset.sum_le_sum (fun S _ => by split <;> simp [hm])
  refine closed_weighted_qubit_application p _ (fun i => ⟨(hp i).1,(hp i).2.le⟩) ha _ ?_
  intro d C hd hC hcap
  have h := plane_weighted_ensemble_dual p hp m hm hm1 ω hω hω1 hη hη1 hpair d C hd hC hcap
  simp_rw [mul_sub, Finset.sum_sub_distrib, inactive_linear] at h ⊢
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib]
  linarith only [h]

#print axioms inactive_linear
#print axioms plane_weighted_ensemble_dual
#print axioms plane_qubit_ensemble_J
end HeterogeneousPlatypus

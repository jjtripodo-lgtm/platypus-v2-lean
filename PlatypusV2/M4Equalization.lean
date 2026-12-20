module
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section
namespace PlatypusV2.M4Equalization
open Set

/-- Continuous scalar scores exchanged by the antipode agree at a unit vector
in every kernel of codimension at most one in a real space of dimension ≥ 3. -/
theorem equalize_on_unbiased_axes
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hd : 3 ≤ Module.finrank ℝ E) (b : E →ₗ[ℝ] ℝ)
    (score : LinearMap.ker b → ℝ)
    (hscore : ContinuousOn score (Metric.sphere 0 1)) :
    ∃ v : LinearMap.ker b, ‖v‖ = 1 ∧ score v = score (-v) := by
  have hdim := b.finrank_range_add_finrank_ker
  have hrange : Module.finrank ℝ ↥(LinearMap.range b) ≤ 1 := by
    simpa only [Module.finrank_self] using (LinearMap.range b).finrank_le
  have hk : 1 < Module.finrank ℝ ↥(LinearMap.ker b) := by omega
  have hrank : 1 < Module.rank ℝ ↥(LinearMap.ker b) := by
    rw [← Module.finrank_eq_rank]
    exact_mod_cast hk
  let sph : Set (LinearMap.ker b) := Metric.sphere 0 1
  have hc : IsConnected sph := isConnected_sphere hrank 0 zero_le_one
  let D : LinearMap.ker b → ℝ := fun v => score v - score (-v)
  have hneg : MapsTo (fun v : LinearMap.ker b => -v) sph sph := by
    intro v hv
    change -v ∈ Metric.sphere 0 1
    change v ∈ Metric.sphere 0 1 at hv
    simpa only [mem_sphere_zero_iff_norm, norm_neg] using hv
  have hD : ContinuousOn D sph :=
    hscore.sub (hscore.comp continuous_neg.continuousOn hneg)
  have hI : (D '' sph).OrdConnected := (hc.image D hD).isPreconnected.ordConnected
  obtain ⟨v,hv⟩ := hc.nonempty
  have hv' : -v ∈ sph := by
    change -v ∈ Metric.sphere 0 1
    change v ∈ Metric.sphere 0 1 at hv
    simpa only [mem_sphere_zero_iff_norm, norm_neg] using hv
  have hm : D v ∈ D '' sph := ⟨v,hv,rfl⟩
  have hm' : D (-v) ∈ D '' sph := ⟨-v,hv',rfl⟩
  have hodd : D (-v) = - D v := by
    dsimp [D]
    rw [neg_neg, neg_sub]
  have hzero : 0 ∈ D '' sph := by
    rcases le_total (D v) 0 with h | h
    · exact hI.out hm hm' ⟨h,by rw [hodd]; exact neg_nonneg.mpr h⟩
    · exact hI.out hm' hm ⟨by rw [hodd]; exact neg_nonpos.mpr h,h⟩
  obtain ⟨u,hu,heq⟩ := hzero
  exact ⟨u,mem_sphere_zero_iff_norm.mp hu,sub_eq_zero.mp heq⟩

/-- Bloch vectors are Euclidean 3-vectors, so the unbiased constraint is a
single linear equation even at zero marginal Bloch vector. -/
theorem equalize_bloch_scores
    (r : EuclideanSpace ℝ (Fin 3))
    (score : EuclideanSpace ℝ (Fin 3) → ℝ)
    (hscore : ContinuousOn score {v | ‖v‖ = 1 ∧ inner ℝ r v = 0}) :
    ∃ v : EuclideanSpace ℝ (Fin 3), ‖v‖ = 1 ∧ inner ℝ r v = 0 ∧
      score v = score (-v) := by
  let b := innerₗ (EuclideanSpace ℝ (Fin 3)) r
  have hd : 3 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by simp
  have hmap : MapsTo (fun v : LinearMap.ker b => v.val) (Metric.sphere 0 1)
      {v | ‖v‖ = 1 ∧ inner ℝ r v = 0} := by
    intro v hv
    exact ⟨mem_sphere_zero_iff_norm.mp hv,v.property⟩
  obtain ⟨v,hv,heq⟩ := equalize_on_unbiased_axes hd b
    (fun v => score v.val) (hscore.comp continuous_subtype_val.continuousOn hmap)
  exact ⟨v.val, hv, v.property, heq⟩

#print axioms equalize_on_unbiased_axes
#print axioms equalize_bloch_scores
end PlatypusV2.M4Equalization

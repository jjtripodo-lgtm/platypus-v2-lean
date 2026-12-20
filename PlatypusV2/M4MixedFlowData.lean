module
public import PlatypusV2.M4MixedSectors
public import Mathlib.Data.Finset.Option

@[expose] public section

namespace PlatypusV2.M4MixedFlowData
set_option maxHeartbeats 700000
open Matrix Finset Set Filter HeterogeneousPlatypus
open PlatypusSectorAverage PlatypusSectorErase PlatypusThermalWeight PlatypusThermalSite PlatypusConcreteBudget
open PlatypusGibbsDensity PlatypusTraceExpVariational PlatypusInertiaResolvent PlatypusThermalDerivative PlatypusOneSiteBudget
open PlatypusV2.M4MixedSectors PlatypusV2.M4PhysicalGibbs PlatypusV2.M4QutritGibbsDomain
open PlatypusV2.M4QutritProfile PlatypusV2.M4RetainedQubitSum
open scoped ComplexOrder Topology
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

abbrev Full (ι : Type*) [Fintype ι] := QSpin (Finset.univ : Finset ι)

omit [Fintype ι] in
theorem eraseNone_erase_some (S : Finset (Option ι)) (i : ι) :
    (S.erase (some i)).eraseNone = S.eraseNone.erase i := by
  ext j
  simp [Finset.mem_eraseNone,Finset.mem_erase]

omit [Fintype ι] in
theorem eraseNone_erase_none (S : Finset (Option ι)) :
    (S.erase none).eraseNone = S.eraseNone := by
  ext j
  simp [Finset.mem_eraseNone,Finset.mem_erase]

theorem qHam (p : ι → ℝ) {H : Matrix (Full ι) (Full ι) ℂ} (hH : H.IsHermitian)
    (S : Finset (Option ι)) : (qSectorAverage p (S := S.eraseNone) H).IsHermitian := qSectorAverage_herm p (S := S.eraseNone) hH

theorem bHam (p : ι → ℝ) {H : Matrix (Full ι) (Full ι) ℂ} (hH : H.IsHermitian)
    (S : Finset (Option ι)) : (biasedSectorAverage p (S := S.eraseNone) (flatExpect H)).IsHermitian := biasedSectorAverage_herm p (S := S.eraseNone) (flatExpect_hermitian hH)

noncomputable def mixedThermal (p : ι → ℝ) {H : Matrix (Full ι) (Full ι) ℂ} (hH : H.IsHermitian)
    (S : Finset (Option ι)) (t : ℝ) : ℝ :=
  if none ∈ S then thermalWeight (qHam p hH S) (1-t) else thermalWeight (bHam p hH S) (1-t)

noncomputable def mixedEntropy (p : ι → ℝ) {H : Matrix (Full ι) (Full ι) ℂ} (hH : H.IsHermitian)
    (S : Finset (Option ι)) (t : ℝ) : ℝ :=
  if none ∈ S then matEntropy (gibbs_pd (smul_hermitian (qHam p hH S) (1/(1-t)))).isHermitian
  else matEntropy (gibbs_pd (smul_hermitian (bHam p hH S) (1/(1-t)))).isHermitian

noncomputable def mixedGeom (p : ι → ℝ) {H : Matrix (Full ι) (Full ι) ℂ} (hH : H.IsHermitian)
    (S : Finset (Option ι)) (i : Option ι) (t : ℝ) : ℝ :=
  match i with
  | none => physicalGibbs (gibbs (smul_hermitian (qHam p hH S) (1/(1-t))))
  | some j => if hj : j ∈ S.eraseNone then
      if none ∈ S then qSectorGeomHet (p j)
        (gibbs_pd (smul_hermitian (qHam p hH S) (1/(1-t)))) ⟨j,hj⟩
      else geomOnHet (p j) (gibbs_pd (smul_hermitian (bHam p hH S) (1/(1-t)))) ⟨j,hj⟩
    else 0

noncomputable def mixedCost (p : ι → ℝ) {H : Matrix (Full ι) (Full ι) ℂ} (hH : H.IsHermitian)
    (S : Finset (Option ι)) (i : Option ι) (t : ℝ) : ℝ :=
  match i with
  | none => fQ (mixedGeom p hH S none t)
  | some j => biasedCost (p j) (mixedGeom p hH S (some j) t)

theorem mixedThermal_pos (p : ι → ℝ) {H : Matrix (Full ι) (Full ι) ℂ} (hH : H.IsHermitian)
    (S : Finset (Option ι)) (t : ℝ) : 0 < mixedThermal p hH S t := by
  unfold mixedThermal
  split <;> exact thermalWeight_pos _ _

theorem mixedThermal_derivative (p : ι → ℝ) {H : Matrix (Full ι) (Full ι) ℂ} (hH : H.IsHermitian)
    (S : Finset (Option ι)) {t : ℝ} (ht : t < 1) :
    HasDerivAt (mixedThermal p hH S) (-mixedThermal p hH S t * mixedEntropy p hH S t) t := by
  unfold mixedThermal mixedEntropy
  by_cases hs : none ∈ S <;> simp only [hs,ite_true,ite_false] <;>
    exact thermalWeight_time_derivative _ ht

theorem mixedThermal_pair (p : ι → ℝ) {H : Matrix (Full ι) (Full ι) ℂ} (hH : H.IsHermitian)
    (S : Finset (Option ι)) {i : Option ι} (hi : i ∈ S) (t : ℝ) :
    mixedThermal p hH (S.erase i) t =
      mixedThermal p hH S t * (mixedGeom p hH S i t)^(1-t) := by
  cases i with
  | none =>
    simp only [mixedThermal,mixedGeom,hi,ite_true,notMem_erase,ite_false]
    change thermalWeight (biasedSectorAverage_herm p (S := (S.erase none).eraseNone)
      (flatExpect_hermitian hH)) (1-t) = _
    rw [eraseNone_erase_none]
    exact qSectorThermal_qutrit_pair p (S := S.eraseNone) hH (1-t)
  | some j =>
    have hj := Finset.mem_eraseNone.mpr hi
    by_cases hs : none ∈ S
    · have he : none ∈ S.erase (some j) := Finset.mem_erase.mpr ⟨by simp,hs⟩
      simp only [mixedThermal,mixedGeom,hs,he,hj,dite_eq_left,ite_true]
      change thermalWeight (qSectorAverage_herm p (S := (S.erase (some j)).eraseNone) hH) (1-t) = _
      rw [eraseNone_erase_some]
      exact qSectorThermal_qubit_pair p (U := Finset.univ) (Finset.subset_univ S.eraseNone) hH ⟨j,hj⟩ (1-t)
    · have he : none ∉ S.erase (some j) := fun hh => hs (Finset.mem_of_mem_erase hh)
      simp only [mixedThermal,mixedGeom,hs,he,hj,dite_eq_left,ite_false]
      change thermalWeight (biasedSectorAverage_herm p (S := (S.erase (some j)).eraseNone)
        (flatExpect_hermitian hH)) (1-t) = _
      rw [eraseNone_erase_some]
      exact sectorWeightHet_pair p (U := Finset.univ) (flatExpect_hermitian hH)
        (Finset.subset_univ S.eraseNone) ⟨j,hj⟩ (1-t)

omit [Fintype ι] in
theorem sum_mixed_cost (f : Option ι → ℝ) (S : Finset (Option ι)) :
    (∑ i ∈ S, f i) = (if none ∈ S then f none else 0) + ∑ i ∈ S.eraseNone, f (some i) := by
  have hm := Finset.sum_map S.eraseNone Function.Embedding.some f
  rw [Finset.map_some_eraseNone] at hm
  change (∑ i ∈ S.erase none, f i) = (∑ i ∈ S.eraseNone, f (some i)) at hm
  rw [← hm]
  split_ifs with h
  · rw [add_comm]
    exact (Finset.sum_erase_add _ _ h).symm
  · rw [erase_eq_of_notMem h,zero_add]

theorem mixedEntropy_budget (p : ι → ℝ) {H : Matrix (Full ι) (Full ι) ℂ} (hH : H.IsHermitian)
    (hp : ∀ i, 1/2 ≤ p i) (hp1 : ∀ i, p i < 1) (S : Finset (Option ι)) (t : ℝ) :
    (∑ i ∈ S, mixedCost p hH S i t) ≤ mixedEntropy p hH S t := by
  rw [sum_mixed_cost]
  by_cases hs : none ∈ S
  · simp only [mixedEntropy,hs,ite_true,mixedCost,mixedGeom]
    let hA := gibbs_pd (smul_hermitian (qHam p hH S) (1/(1-t)))
    have h := qSectorEntropyHet_budget p hA (gibbs_trace _) hp hp1
    rw [← Finset.sum_coe_sort S.eraseNone]
    simpa only [dite_eq_left,Subtype.property,hs,ite_true] using h
  · simp only [mixedEntropy,hs,ite_false,zero_add,mixedCost,mixedGeom]
    let hA := gibbs_pd (smul_hermitian (bHam p hH S) (1/(1-t)))
    obtain ⟨x,hx,hg,hc⟩ := sectorEntropyHet_budget p hA (gibbs_trace _) hp hp1
    rw [← Finset.sum_coe_sort S.eraseNone]
    simp only [dite_eq_left,Subtype.property]
    have hs' : (∑ i : {j // j ∈ S.eraseNone},
      biasedCost (p i.1) (geomOnHet (p i.1) hA i)) = ∑ i, Real.binEntropy (x i) := by
      apply Finset.sum_congr rfl
      intro i _
      exact biasedCost_preimage_eq (hp i) (hp1 i) (hx i) (hg i)
    exact hs'.le.trans hc

theorem thermal_time_zero {κ : Type*} [Fintype κ] [DecidableEq κ] [Nonempty κ]
    {A : Matrix κ κ ℂ} (hA : A.IsHermitian) :
    Tendsto (fun t : ℝ => thermalWeight hA (1-t)) (𝓝[>] (0:ℝ))
      (𝓝 (matExp hA).trace.re) := by
  have he : (fun t : ℝ => thermalWeight hA (1-t)) =
      fun t => Real.exp ((1-t)*Real.log (z hA.eigenvalues (1-t))) := by
    funext t
    exact thermalWeight_eq_exp hA _
  have hz : ContinuousAt (fun t : ℝ => z hA.eigenvalues (1-t)) 0 := by
    unfold z
    exact tendsto_finsetSum _ (fun j _ =>
      (show ContinuousAt (fun t : ℝ => Real.exp (hA.eigenvalues j / (1-t))) 0 by
        fun_prop (disch := norm_num)).tendsto)
  have hzpos : 0 < z hA.eigenvalues (1-0) := z_pos _ _
  have hlog := hz.log hzpos.ne'
  have hcont : ContinuousAt (fun t : ℝ => Real.exp ((1-t)*Real.log (z hA.eigenvalues (1-t)))) 0 := by
    fun_prop
  rw [he]
  have h := hcont.tendsto.mono_left (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  simp only [sub_zero,one_mul,Real.exp_log (z_pos _ _)] at h
  unfold z at h
  unfold matExp
  rw [PlatypusGibbsDensity.spectral_trace,Complex.re_sum]
  simpa only [div_one,Complex.ofReal_re,z] using h

theorem thermal_time_one {κ : Type*} [Fintype κ] [DecidableEq κ] [Nonempty κ]
    {A : Matrix κ κ ℂ} (hA : A.IsHermitian) :
    Tendsto (fun t : ℝ => thermalWeight hA (1-t)) (𝓝[<] (1:ℝ))
      (𝓝 (Real.exp (maxEigHet hA))) := by
  have h₁ : Tendsto (fun t : ℝ => 1-t) (𝓝[<] 1) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have h : ContinuousAt (fun t : ℝ => 1-t) 1 := by fun_prop
      simpa using h.tendsto.mono_left (show 𝓝[<] (1:ℝ) ≤ 𝓝 1 from nhdsWithin_le_nhds)
    · have h : ∀ᶠ t : ℝ in 𝓝[<] 1, t ∈ Iio (1:ℝ) := self_mem_nhdsWithin
      exact h.mono (fun t ht => show 0 < 1-t from sub_pos.mpr ht)
  exact (thermalWeightHet_endpoint hA).comp h₁

noncomputable def mixedThermalZero (p : ι → ℝ) {H : Matrix (Full ι) (Full ι) ℂ} (hH : H.IsHermitian)
    (S : Finset (Option ι)) : ℝ :=
  if none ∈ S then (matExp (qHam p hH S)).trace.re else (matExp (bHam p hH S)).trace.re

noncomputable def mixedThermalOne (p : ι → ℝ) {H : Matrix (Full ι) (Full ι) ℂ} (hH : H.IsHermitian)
    (S : Finset (Option ι)) : ℝ :=
  if none ∈ S then Real.exp (maxEigHet (qHam p hH S)) else Real.exp (maxEigHet (bHam p hH S))

theorem mixedThermal_zero (p : ι → ℝ) {H : Matrix (Full ι) (Full ι) ℂ} (hH : H.IsHermitian)
    (S : Finset (Option ι)) :
    Tendsto (mixedThermal p hH S) (𝓝[>] (0:ℝ)) (𝓝 (mixedThermalZero p hH S)) := by
  unfold mixedThermal mixedThermalZero
  by_cases hs : none ∈ S <;> simp only [hs,ite_true,ite_false] <;> exact thermal_time_zero _

theorem mixedThermal_one (p : ι → ℝ) {H : Matrix (Full ι) (Full ι) ℂ} (hH : H.IsHermitian)
    (S : Finset (Option ι)) :
    Tendsto (mixedThermal p hH S) (𝓝[<] (1:ℝ)) (𝓝 (mixedThermalOne p hH S)) := by
  unfold mixedThermal mixedThermalOne
  by_cases hs : none ∈ S <;> simp only [hs,ite_true,ite_false] <;> exact thermal_time_one _

theorem mixedThermalZero_univ (p : ι → ℝ) {H : Matrix (Full ι) (Full ι) ℂ} (hH : H.IsHermitian) :
    mixedThermalZero p hH Finset.univ = (matExp hH).trace.re := by
  rw [mixedThermalZero,ite_eq_left (Finset.mem_univ none)]
  have h : (Finset.univ : Finset (Option ι)).eraseNone = Finset.univ := by ext j; simp [mem_eraseNone]
  have he (S : Finset ι) (hS : S = Finset.univ) :
      (matExp (qSectorAverage_herm p (S := S) hH)).trace.re = (matExp hH).trace.re := by
    subst S
    exact traceExp_congr _ _ (qSectorAverage_full p H)
  exact he _ h

theorem mixedGeom_qutrit_domain (p : ι → ℝ) {H : Matrix (Full ι) (Full ι) ℂ}
    (hH : H.IsHermitian) (S : Finset (Option ι)) (t : ℝ) :
    mixedGeom p hH S none t ∈ Set.Ioc 0 (1/3) :=
  physicalGibbs_domain (gibbs_pd _) (gibbs_trace _)

theorem mixedGeom_qubit_preimage (p : ι → ℝ) {H : Matrix (Full ι) (Full ι) ℂ}
    (hH : H.IsHermitian) (S : Finset (Option ι)) {j : ι} (hj : some j ∈ S)
    (hp : 0 < p j) (hp1 : p j < 1) (t : ℝ) :
    ∃ x ∈ Icc (p j) 1, beadPower (p j) 1 x = mixedGeom p hH S (some j) t := by
  have he := Finset.mem_eraseNone.mpr hj
  by_cases hs : none ∈ S
  · simp only [mixedGeom,he,dite_eq_left,hs,ite_true,qSectorGeomHet]
    apply actual_bead_preimage _ _ hp hp1
    exact (trace_reindex _ (qPackErase he)).trans (gibbs_trace _)
  · simp only [mixedGeom,he,dite_eq_left,hs,ite_false,geomOnHet]
    apply actual_bead_preimage _ _ hp hp1
    exact (trace_reindex _ (packErase he)).trans (gibbs_trace _)

#print axioms mixedThermalZero_univ
#print axioms mixedGeom_qubit_preimage
#print axioms mixedThermal_derivative
#print axioms mixedThermal_pair
#print axioms mixedEntropy_budget
end PlatypusV2.M4MixedFlowData

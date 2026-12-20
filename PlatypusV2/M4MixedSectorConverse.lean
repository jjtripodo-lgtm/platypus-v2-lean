module
public import PlatypusV2.M4MixedFlowData
public import PlatypusSectorConverse

@[expose] public section

namespace PlatypusV2.M4MixedSectorConverse
open Matrix Finset HeterogeneousPlatypus PlatypusTraceExpVariational
open PlatypusSectorAverage PlatypusSectorConverse PlatypusSmoothEnvironment
open M4MixedFlowData M4MixedSectors M4PhysicalGibbs
open scoped ComplexOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Receiver reset entropy, sitewise, in natural logarithm units. -/
noncomputable def resetLog (p : ι → ℝ) (i : Option ι) : ℝ :=
  i.elim (Real.log 3) (fun i => Real.binEntropy (p i))

noncomputable def energy (p : ι → ℝ)
    (ωq : ∀ S : Finset (Option ι), Matrix (QSpin S.eraseNone) (QSpin S.eraseNone) ℂ)
    (ωb : ∀ S : Finset (Option ι), Matrix (Spin S.eraseNone) (Spin S.eraseNone) ℂ)
    (H : Matrix (Full ι) (Full ι) ℂ) (S : Finset (Option ι)) : ℝ :=
  if none ∈ S then (ωq S * qSectorAverage p H).trace.re else
    (ωb S * biasedSectorAverage p (flatExpect H)).trace.re

/-- The actual Gibbs smoothing/finite logsum dual transfers a mixed matrix
bound into the mixed ensemble objective. The remaining trace pairing is
explicit; this result alone does not implement the input pinching channel. -/
theorem mixed_erasure_ensemble_converse
    (p : ι → ℝ) (m : Finset (Option ι) → ℝ) (hm : ∀ S, 0 ≤ m S) (hm1 : ∑ S, m S = 1)
    (ωq : ∀ S : Finset (Option ι), Matrix (QSpin S.eraseNone) (QSpin S.eraseNone) ℂ)
    (ωb : ∀ S : Finset (Option ι), Matrix (Spin S.eraseNone) (Spin S.eraseNone) ℂ)
    (hωq : ∀ S, none ∈ S → (ωq S).PosSemidef)
    (hωq1 : ∀ S, none ∈ S → (ωq S).trace.re = 1)
    (hωb : ∀ S, none ∉ S → (ωb S).PosSemidef)
    (hωb1 : ∀ S, none ∉ S → (ωb S).trace.re = 1)
    {η : Matrix (Full ι) (Full ι) ℂ} (hη : η.PosSemidef) (hη1 : η.trace.re = 1)
    (hpair : ∀ H : Matrix (Full ι) (Full ι) ℂ,
      (η*H).trace.re = ∑ S, m S * energy p ωq ωb H S)
    {C : ℝ}
    (htensor : ∀ {H : Matrix (Full ι) (Full ι) ℂ} (hH : H.IsHermitian),
      (∑ S : Finset (Option ι), (∏ i ∈ Finset.univ \ S,
        i.elim 3 (fun j => Real.exp (Real.binEntropy (p j)))) * mixedThermalOne p hH S) ≤
        C * (matExp hH).trace.re) :
    (∑ S : Finset (Option ι), m S*((∑ i ∈ Finset.univ \ S, resetLog p i)-Real.log (m S))) -
      matEntropy hη.isHermitian ≤ Real.log C := by
  apply le_of_forall_pos_le_add
  intro δ hδ
  obtain ⟨H,hH,hHtr,hSmooth⟩ := matrix_smooth_witness hη hη1 hδ
  rw [hpair H] at hSmooth
  let μ (S : Finset (Option ι)) := if none ∈ S then maxEigHet (qHam p hH S)
    else maxEigHet (bHam p hH S)
  let a (S : Finset (Option ι)) := (∑ i ∈ Finset.univ \ S, resetLog p i) + μ S
  have hl (S : Finset (Option ι)) : energy p ωq ωb H S ≤ μ S := by
    by_cases hs : none ∈ S
    · simpa only [energy,μ,hs,ite_true,maxEigHet,PlatypusErasureTrace.maxEig] using trace_energy_le_max (hωq S hs) (hωq1 S hs) (qHam p hH S)
    · simpa only [energy,μ,hs,ite_false,maxEigHet,PlatypusErasureTrace.maxEig] using trace_energy_le_max (hωb S hs) (hωb1 S hs) (bHam p hH S)
  have hbound :
      (∑ S : Finset (Option ι), m S*((∑ i ∈ Finset.univ \ S, resetLog p i)-Real.log (m S))) +
      (∑ S, m S*energy p ωq ωb H S) ≤ ∑ S, m S*(a S-Real.log (m S)) := by
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro S _
    have hh := mul_le_mul_of_nonneg_left (hl S) (hm S)
    unfold a
    linarith only [hh]
  have hsum := finite_logsum m a hm hm1
  have hz : 0 < ∑ S : Finset (Option ι), Real.exp (a S) :=
    sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty
  have he : ∑ S : Finset (Option ι), Real.exp (a S) =
      ∑ S : Finset (Option ι), (∏ i ∈ Finset.univ \ S,
        i.elim 3 (fun j => Real.exp (Real.binEntropy (p j)))) * mixedThermalOne p hH S := by
    apply sum_congr rfl
    intro S _
    unfold a
    rw [Real.exp_add, Real.exp_sum]
    congr 1
    · apply prod_congr rfl
      intro i _
      cases i <;> simp [resetLog,Real.exp_log (show (0:ℝ)<3 by norm_num)]
    · by_cases hs : none ∈ S <;> simp [μ,mixedThermalOne,hs]
  have ht := htensor hH
  rw [hHtr,mul_one] at ht
  have hf := Real.log_le_log hz (he.trans_le ht)
  have hval := hbound.trans (hsum.trans hf)
  linarith only [hSmooth,hval]

#print axioms mixed_erasure_ensemble_converse
end PlatypusV2.M4MixedSectorConverse

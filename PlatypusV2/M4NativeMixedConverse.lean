module
public import PlatypusV2.M4NativeMixedCoordinates
public import PlatypusV2.M4MixedSectorConverse

@[expose] public section

namespace PlatypusV2.M4NativeMixedPinch
open Matrix Finset PlanePhysicalFlags PlaneSectorDensity PlanePhysicalPinch PlaneDependentEntropy
open M4MixedSectorConverse M4MixedFlowData M4MixedSectors PlatypusSectorAverage
open PlatypusTraceExpVariational PlatypusConcreteBudget
open scoped ComplexOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def normalizedTotal (z : Option ι → Bool)
    (ρ : Matrix (InMixed ι) (InMixed ι) ℂ) : Matrix (SectorIndex Site z) (SectorIndex Site z) ℂ :=
  if sectorMass z ρ = 0 then
    ((Fintype.card (SectorIndex Site z) : ℝ)⁻¹) • 1
  else normalized z ρ

instance (i : Option ι) : Nonempty (Site i) := by cases i <;> exact inferInstance

theorem normalizedTotal_psd (z : Option ι → Bool)
    {ρ : Matrix (InMixed ι) (InMixed ι) ℂ} (hρ : ρ.PosSemidef) :
    (normalizedTotal z ρ).PosSemidef := by
  unfold normalizedTotal
  split
  · exact Matrix.PosSemidef.one.smul (by positivity)
  · exact normalized_psd z hρ

theorem normalizedTotal_trace (z : Option ι → Bool)
    {ρ : Matrix (InMixed ι) (InMixed ι) ℂ} (hρ : ρ.PosSemidef) :
    (normalizedTotal z ρ).trace = 1 := by
  unfold normalizedTotal
  split
  · rw [Matrix.trace_smul,Matrix.trace_one,Complex.real_smul]
    push_cast
    exact inv_mul_cancel₀ (by exact_mod_cast (Fintype.card_pos : 0<Fintype.card (SectorIndex Site z)).ne')
  · exact normalized_trace z hρ (lt_of_le_of_ne (sectorMass_nonneg z hρ) (Ne.symm ‹sectorMass z ρ ≠ 0›))

theorem normalizedTotal_scaled (z : Option ι → Bool)
    {ρ : Matrix (InMixed ι) (InMixed ι) ℂ} (hρ : ρ.PosSemidef) :
    (sectorMass z ρ : ℂ) • normalizedTotal z ρ = restricted z ρ := by
  unfold normalizedTotal
  split
  · rw [‹sectorMass z ρ = 0›,Complex.ofReal_zero,zero_smul]
    exact (null_sector_is_zero z hρ ‹_›).symm
  · exact sector_mass_rescale z hρ

def envEquiv : OutMixed ι ≃ Envs (Site (ι := ι)) (fun _ => Empty) where
  toFun := inEnv
  invFun e i := match e i with | Sum.inl a => a | Sum.inr q => Empty.elim q
  left_inv _ := rfl
  right_inv e := by
    funext i
    change (Sum.inl (match e i with | Sum.inl a => a | Sum.inr q => Empty.elim q)) = e i
    cases e i with
    | inl _ => rfl
    | inr q => exact Empty.elim q

def fullEnvEquiv : Full ι ≃ Envs (Site (ι := ι)) (fun _ => Empty) := toFull.symm.trans envEquiv

noncomputable def η (p : ι → ℝ) (ρ : Matrix (InMixed ι) (InMixed ι) ℂ) :
    Matrix (Full ι) (Full ι) ℂ :=
  Matrix.submatrix (tensorEnv (reset p) ρ) fullEnvEquiv fullEnvEquiv

/-- Actual native coherent-information upper bound given the verified weighted
matrix inequality. All state normalization, pinching and complementary
trace pairings are supplied by the physical maps, including zero sectors. -/
theorem physical_mixed_nats_upper
    (p : ι → ℝ) (hp : ∀ j, p j ∈ Set.Icc (0:ℝ) 1)
    (ρ : Matrix (InMixed ι) (InMixed ι) ℂ) (hρ : ρ.PosSemidef) (hρ1 : ρ.trace=1)
    {C : ℝ}
    (htensor : ∀ {H : Matrix (Full ι) (Full ι) ℂ} (hH : H.IsHermitian),
      (∑ S : Finset (Option ι), (∏ i ∈ Finset.univ \ S,
        i.elim 3 (fun j => Real.exp (Real.binEntropy (p j)))) * mixedThermalOne p hH S) ≤
        C * (matExp hH).trace.re) :
    coherent (reset p) ρ hρ ≤ Real.log C := by
  let n (S : Finset (Option ι)) := normalizedTotal (activityOf S) ρ
  let qω (S : Finset (Option ι)) : Matrix (QSpin S.eraseNone) _ ℂ :=
    if h : none ∈ S then (n S).submatrix (activeQEq S h).symm (activeQEq S h).symm else 0
  let bω (S : Finset (Option ι)) : Matrix (Spin S.eraseNone) _ ℂ :=
    if h : none ∉ S then (n S).submatrix (activeBEq S h).symm (activeBEq S h).symm else 0
  have hpinch := physical_mixed_pinched_objective p hp ρ hρ hρ1
  have hη : (η p ρ).PosSemidef := (tensorEnv_psd (reset p) hρ).submatrix fullEnvEquiv
  have hη1 : (η p ρ).trace.re = 1 := by
    rw [η,trace_reindex (tensorEnv (reset p) ρ) fullEnvEquiv,hpinch.2.1]
    rfl
  have hpairs (H : Matrix (Full ι) (Full ι) ℂ) :
      (η p ρ*H).trace.re =
        ∑ S : Finset (Option ι), mass ρ S*energy p qω bω H S := by
    have hηr : (η p ρ).submatrix toFull toFull = Matrix.submatrix (tensorEnv (reset p) ρ) inEnv inEnv := by
      ext a b
      change tensorEnv (reset p) ρ (inEnv (toFull.symm (toFull a)))
        (inEnv (toFull.symm (toFull b))) = _
      rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
      rfl
    rw [← trace_reindex (η p ρ*H) toFull,← Matrix.submatrix_mul_equiv (η p ρ) H toFull toFull toFull,hηr,
      physical_environment_decomposition p hp,Finset.sum_mul,Matrix.trace_sum,Complex.re_sum]
    rw [← (Equiv.sum_comp labels.symm
      (fun z : Option ι → Bool => (nativeLift p z (restricted z ρ) *
        H.submatrix toFull toFull).trace.re))]
    apply sum_congr rfl
    intro S _
    change (nativeLift p (activityOf S) (restricted (activityOf S) ρ) *
      H.submatrix toFull toFull).trace.re = _
    rw [native_pair,← normalizedTotal_scaled (activityOf S) hρ,Matrix.smul_mul,
      Matrix.trace_smul,smul_eq_mul,Complex.re_ofReal_mul]
    apply congrArg (fun x => mass ρ S*x)
    unfold energy
    by_cases hS : none ∈ S
    · rw [ite_eq_left hS]
      rw [← trace_reindex (normalizedTotal (activityOf S) ρ * nativeAverage p (activityOf S) (H.submatrix toFull toFull)) (activeQEq S hS).symm,
        ← Matrix.submatrix_mul_equiv (normalizedTotal (activityOf S) ρ)
          (nativeAverage p (activityOf S) (H.submatrix toFull toFull))
          (activeQEq S hS).symm (activeQEq S hS).symm (activeQEq S hS).symm,
        nativeAverage_q p S hS H]
      simp [qω,hS,n]
    · rw [ite_eq_right hS]
      rw [← trace_reindex (normalizedTotal (activityOf S) ρ * nativeAverage p (activityOf S) (H.submatrix toFull toFull)) (activeBEq S hS).symm,
        ← Matrix.submatrix_mul_equiv (normalizedTotal (activityOf S) ρ)
          (nativeAverage p (activityOf S) (H.submatrix toFull toFull))
          (activeBEq S hS).symm (activeBEq S hS).symm (activeBEq S hS).symm,
        nativeAverage_b p S hS H]
      simp [bω,hS,n]
  have hmain := mixed_erasure_ensemble_converse p (mass ρ)
    (fun S => sectorMass_nonneg _ hρ) (mass_sum hρ hρ1) qω bω
    (fun S hs => by simpa [qω,hs] using (normalizedTotal_psd (activityOf S) hρ).submatrix (activeQEq S hs).symm)
    (fun S hs => by simp [qω,hs,n,trace_reindex,normalizedTotal_trace _ hρ])
    (fun S hs => by simpa [bω,hs] using (normalizedTotal_psd (activityOf S) hρ).submatrix (activeBEq S hs).symm)
    (fun S hs => by simp [bω,hs,n,trace_reindex,normalizedTotal_trace _ hρ])
    hη hη1 hpairs htensor
  have hent : TriangleMatrixEntropy.entropy _ (tensorEnv_psd (reset p) hρ) =
      matEntropy hη.isHermitian := by
    rw [← entropy_reindex_equiv fullEnvEquiv _ hη]
    unfold TriangleMatrixEntropy.entropy matEntropy
    rw [PlatypusMatrixLogWeights.trace_spectralMatrix]
    simp only [PlatypusMatrixLogWeights.spectralWeight_self_eq, Real.negMulLog_eq_neg,
      Finset.sum_neg_distrib, mul_comm]
    rfl
  have hh := hpinch.2.2
  rw [label_entropy_eq,hent] at hh
  exact hh.trans hmain

#print axioms physical_mixed_nats_upper
end PlatypusV2.M4NativeMixedPinch

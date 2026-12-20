module
public import PlatypusV2.M4NativeMixedNearAdd
public import PlatypusV2.M4NativeMixedIsometry
public import PhysicalBiasedClosedMaximum

@[expose] public section

namespace PlatypusV2.M4NativeMixedPinch
open Matrix Finset Filter PlanePhysicalFlags PlanePhysicalReceiver PlanePhysicalPinch
open HeterogeneousPlatypus PlatypusTraceExpVariational M4ExplicitClock M4SlackClock
open scoped ComplexOrder Topology Matrix.Norms.L2Operator
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

abbrev NativeB (ι : Type*) := Recvs (Site (ι := ι)) (fun _ => Empty)
abbrev NativeE (ι : Type*) := Envs (Site (ι := ι)) (fun _ => Empty)

omit [Fintype ι] [DecidableEq ι] in
theorem reset_continuous (i : Option ι) (e : Env (Site i) Empty) :
    Continuous (fun p : ι → ℝ => reset p i e) := by
  cases e with
  | inr e => exact Empty.elim e
  | inl a =>
    cases i with
    | none =>
      change Continuous (fun _ : (ι → ℝ) => ((Real.sqrt (1/3):ℝ) : ℂ))
      exact continuous_const
    | some j =>
      cases a
      · exact Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp (continuous_apply j))
      · exact Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp
          (continuous_const.sub (continuous_apply j)))

omit [Fintype ι] [DecidableEq ι] in
theorem amp_continuous (i : Option ι) (b : Recv (Site i) Empty)
    (e : Env (Site i) Empty) (a : In (Site i)) :
    Continuous (fun p : ι → ℝ => amp (reset p i) b e a) := by
  unfold amp
  split
  · split
    · exact reset_continuous i e
    · exact continuous_const
  · split <;> exact continuous_const
  · exact continuous_const

omit [DecidableEq ι] in
theorem tensorAmp_continuous (b : NativeB ι) (e : NativeE ι) (a : InMixed ι) :
    Continuous (fun p : ι → ℝ => tensorAmp (reset p) b e a) := by
  unfold tensorAmp
  exact continuous_finsetProd _ (fun i _ => amp_continuous i (b i) (e i) (a i))

theorem receiver_native_trace (p : ι → ℝ) (hp : ∀ i, p i ∈ Set.Icc (0:ℝ) 1)
    (ρ : Matrix (InMixed ι) (InMixed ι) ℂ) :
    Matrix.trace (tensorRecv (reset p) ρ : Matrix (NativeB ι) (NativeB ι) ℂ) = ρ.trace := by
  let M := tensorV (reset p) * ρ * (tensorV (reset p))ᴴ
  calc
    _ = M.trace := by
      unfold Matrix.trace Matrix.diag
      rw [Fintype.sum_prod_type]
      rfl
    _ = _ := by
      unfold M
      rw [Matrix.trace_mul_comm,← Matrix.mul_assoc,mixed_tensor_isometry p hp,one_mul]

theorem environment_native_trace (p : ι → ℝ) (hp : ∀ i, p i ∈ Set.Icc (0:ℝ) 1)
    (ρ : Matrix (InMixed ι) (InMixed ι) ℂ) :
    Matrix.trace (tensorEnv (reset p) ρ : Matrix (NativeE ι) (NativeE ι) ℂ) = ρ.trace := by
  rw [← receiver_native_trace p hp ρ]
  unfold Matrix.trace Matrix.diag tensorRecv
  simp_rw [tensorEnv_is_partial_trace]
  exact Finset.sum_comm

theorem continuous_receiver_native (ρ : Matrix (InMixed ι) (InMixed ι) ℂ) :
    Continuous (fun p : ι → ℝ => (tensorRecv (reset p) ρ : Matrix (NativeB ι) (NativeB ι) ℂ)) := by
  apply continuous_pi
  intro b
  apply continuous_pi
  intro c
  simp only [tensorRecv,Matrix.mul_apply,Matrix.conjTranspose_apply,tensorV]
  apply continuous_finsetSum
  intro e _
  apply continuous_finsetSum
  intro y _
  apply Continuous.mul _ ((tensorAmp_continuous c e y).star)
  apply continuous_finsetSum
  intro x _
  exact (tensorAmp_continuous b e x).mul continuous_const

theorem continuous_environment_native (ρ : Matrix (InMixed ι) (InMixed ι) ℂ) :
    Continuous (fun p : ι → ℝ => (tensorEnv (reset p) ρ : Matrix (NativeE ι) (NativeE ι) ℂ)) := by
  apply continuous_pi
  intro e
  apply continuous_pi
  intro f
  simp only [tensorEnv_is_partial_trace,Matrix.mul_apply,Matrix.conjTranspose_apply,tensorV]
  apply continuous_finsetSum
  intro b _
  apply continuous_finsetSum
  intro y _
  apply Continuous.mul _ ((tensorAmp_continuous b f y).star)
  apply continuous_finsetSum
  intro x _
  exact (tensorAmp_continuous b e x).mul continuous_const

theorem native_entropy_cfc_eq {κ : Type*} [Fintype κ] [DecidableEq κ]
    {A : Matrix κ κ ℂ} (hA : A.PosSemidef) :
    TriangleMatrixEntropy.entropy A hA = entropyCFC A := by
  rw [← matEntropy_eq_entropyCFC hA.isHermitian]
  unfold TriangleMatrixEntropy.entropy matEntropy
  rw [PlatypusMatrixLogWeights.trace_spectralMatrix]
  simp only [PlatypusMatrixLogWeights.spectralWeight_self_eq, Real.negMulLog_eq_neg,
    Finset.sum_neg_distrib, mul_comm]

theorem native_coherent_continuousOn {ρ : Matrix (InMixed ι) (InMixed ι) ℂ}
    (hρ : ρ.PosSemidef) (hρ1 : ρ.trace=1) :
    ContinuousOn (fun p : ι → ℝ => coherent (reset p) ρ hρ)
      {p | ∀ i, p i ∈ Set.Icc (0:ℝ) 1} := by
  rw [show (fun p : ι → ℝ => coherent (reset p) ρ hρ) =
    (fun p : ι → ℝ =>
      entropyCFC (tensorRecv (reset p) ρ : Matrix (NativeB ι) (NativeB ι) ℂ) -
      entropyCFC (tensorEnv (reset p) ρ : Matrix (NativeE ι) (NativeE ι) ℂ)) by
    funext p
    unfold coherent
    rw [native_entropy_cfc_eq (tensorRecv_psd (reset p) hρ),
      native_entropy_cfc_eq (tensorEnv_psd (reset p) hρ)]]
  apply ContinuousOn.sub
  · apply entropyCFC_cont_densityHet.comp (continuous_receiver_native ρ).continuousOn
    intro p hp
    exact ⟨tensorRecv_psd (reset p) hρ,(receiver_native_trace p hp ρ).trans hρ1⟩
  · apply entropyCFC_cont_densityHet.comp (continuous_environment_native ρ).continuousOn
    intro p hp
    exact ⟨tensorEnv_psd (reset p) hρ,(environment_native_trace p hp ρ).trans hρ1⟩

theorem native_coherent_endpoint_limit (p : ι → ℝ) (hp : ∀ i, p i ∈ Set.Icc (1/2:ℝ) 1)
    (ρ : Matrix (InMixed ι) (InMixed ι) ℂ) (hρ : ρ.PosSemidef) (hρ1 : ρ.trace=1) :
    Tendsto (fun t => coherent (reset (endpointPathHet p t)) ρ hρ)
      (𝓝[<] (1:ℝ)) (𝓝 (coherent (reset p) ρ hρ)) := by
  have hAt := ((continuous_endpointPathHet p).continuousAt (x := (1:ℝ))).tendsto
  rw [endpointPath_at_oneHet] at hAt
  have hP : Tendsto (endpointPathHet p) (𝓝[<] (1:ℝ))
      (𝓝[{q : ι → ℝ | ∀ i, q i ∈ Set.Icc (0:ℝ) 1}] p) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨hAt.mono_left nhdsWithin_le_nhds,?_⟩
    filter_upwards [self_mem_nhdsWithin, (eventually_gt_nhds (show (1/2:ℝ)<1 by norm_num)).filter_mono
      (show 𝓝[<] (1:ℝ) ≤ 𝓝 1 from nhdsWithin_le_nhds)] with t ht hₜ
    intro i
    have h := endpointPath_interiorHet p hp ⟨hₜ.le,ht⟩ i
    exact ⟨(show (0:ℝ) ≤ 1/2 by norm_num).trans h.1,h.2.le⟩
  exact (native_coherent_continuousOn hρ hρ1 p
    (fun i => ⟨(show (0:ℝ) ≤ 1/2 by norm_num).trans (hp i).1,(hp i).2⟩)).tendsto.comp hP

theorem physical_mixed_nearadd_closed
    {κ : Type*} [Fintype κ]
    {s : ℝ} (hs : 1 < s) (he : s^3=s^2+1)
    (u v cap : κ → ℝ) (hu : ∀ i, 0 ≤ u i)
    (huv : ∀ i, u i ≤ v i) (hv : ∀ i, v i ≤ 1) (hc : ∀ i, 0 ≤ cap i)
    (hcap : ∀ t ∈ Set.Ioo (0:ℝ) 1, ∀ z ≥ 0,
      M4ActualGrid.F.real t z (Real.log s) ≤ stepRate u v cap t)
    (p : ι → ℝ) (hp : ∀ i, p i ∈ Set.Icc (1/2:ℝ) 1)
    (ρ : Matrix (InMixed ι) (InMixed ι) ℂ) (hρ : ρ.PosSemidef) (hρ1 : ρ.trace=1) :
    coherent (reset p) ρ hρ ≤ (∑ i, cap i*(v i-u i)) + Real.log s +
      ∑ i, Real.log (scalarCapacityValue (p i)) := by
  refine le_of_tendsto_of_tendsto (native_coherent_endpoint_limit p hp ρ hρ hρ1)
    ((endpointPath_scalar_limitHet p).const_add ((∑ i, cap i*(v i-u i)) + Real.log s)) ?_
  filter_upwards [self_mem_nhdsWithin, (eventually_gt_nhds (show (1/2:ℝ)<1 by norm_num)).filter_mono
    (show 𝓝[<] (1:ℝ) ≤ 𝓝 1 from nhdsWithin_le_nhds)] with t ht hₜ
  let q := endpointPathHet p t
  have hq : ∀ i, q i ∈ Set.Ico (1/2) 1 :=
    endpointPath_interiorHet p hp ⟨hₜ.le,ht⟩
  obtain ⟨x,hx,hxopt,hbound⟩ := physical_mixed_nearadd_uniform
    hs he u v cap hu huv hv hc hcap q hq
  have heQ (i : ι) : scalarCapacityValue (q i) = biasedObjective (q i) (x i) := by
    have hh : IsGreatest (biasedObjective (q i) '' Set.Icc (1/2) 1) (biasedObjective (q i) (x i)) := by
      refine ⟨⟨x i,⟨(hq i).1.trans (hx i).1.le,(hx i).2.le⟩,rfl⟩,?_⟩
      intro y hy
      obtain ⟨z,hz,rfl⟩ := hy
      exact hxopt i z ⟨by linarith [hz.1],hz.2⟩
    exact hh.csSup_eq
  have h := hbound ρ hρ hρ1
  change _ ≤ (∑ i, cap i*(v i-u i)) + Real.log s +
    ∑ i, Real.log (scalarCapacityValue (q i))
  simpa only [heQ,biasedObjective] using h

#print axioms native_coherent_endpoint_limit
#print axioms physical_mixed_nearadd_closed
end PlatypusV2.M4NativeMixedPinch

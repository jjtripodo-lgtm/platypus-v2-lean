module
public import PhysicalBiasedClosedMaximum
public import PlatypusV2.M4MixedRelease

@[expose] public section

namespace AllParameterPlatypus
open Matrix Finset
open scoped ComplexOrder
open HeterogeneousPlatypus PlatypusTraceExpVariational PlatypusMatrixLogWeights PlatypusGibbsDensity

abbrev Input (n : ℕ) := Fin n → Fin 3
abbrev Receive (n : ℕ) := Fin n → Fin 3
abbrev Environment (n : ℕ) := Fin n → Fin 2
abbrev Density (n : ℕ) :=
  {ρ : Matrix (Input n) (Input n) ℂ // ρ.PosSemidef ∧ ρ.trace = 1}

noncomputable def amplitude (s : ℝ) (b : Fin 3) (e : Fin 2) (x : Fin 3) : ℂ :=
  if x = 0 then
    if b = 0 ∧ e = 0 then (Real.sqrt s : ℂ)
    else if b = 1 ∧ e = 1 then (Real.sqrt (1-s) : ℂ) else 0
  else if b = 2 ∧ ((x = 1 ∧ e = 0) ∨ (x = 2 ∧ e = 1)) then 1 else 0

noncomputable def tensorIsometry {n : ℕ} (s : Fin n → ℝ) :
    Matrix (Receive n × Environment n) (Input n) ℂ :=
  fun z x => ∏ i, amplitude (s i) (z.1 i) (z.2 i) (x i)

noncomputable def dilated {n : ℕ} (s : Fin n → ℝ) (ρ : Matrix (Input n) (Input n) ℂ) :
    Matrix (Receive n × Environment n) (Receive n × Environment n) ℂ :=
  tensorIsometry s * ρ * (tensorIsometry s)ᴴ

noncomputable def outputB {n : ℕ} (s : Fin n → ℝ) (ρ : Matrix (Input n) (Input n) ℂ) :
    Matrix (Receive n) (Receive n) ℂ :=
  ∑ e : Environment n, (dilated s ρ).submatrix (fun b => (b,e)) (fun b => (b,e))

noncomputable def outputE {n : ℕ} (s : Fin n → ℝ) (ρ : Matrix (Input n) (Input n) ℂ) :
    Matrix (Environment n) (Environment n) ℂ :=
  ∑ b : Receive n, (dilated s ρ).submatrix (fun e => (b,e)) (fun e => (b,e))

noncomputable def entropy {I : Type*} [Fintype I] [DecidableEq I] (M : Matrix I I ℂ) : ℝ := by
  classical
  exact if h : M.IsHermitian then -(∑ i, h.eigenvalues i * Real.log (h.eigenvalues i)) else 0

noncomputable def coherentNats {n : ℕ} (s : Fin n → ℝ) (ρ : Density n) : ℝ :=
  entropy (outputB s ρ.val) - entropy (outputE s ρ.val)

noncomputable def C (p : ℝ) : ℝ :=
  sSup ((fun x : ℝ => x+Real.exp (Real.binEntropy p)*(x^p*(1-x)^(1-p))) '' Set.Icc (1/2:ℝ) 1)

theorem C_eq_scalarCapacityValue (p : ℝ) : C p = scalarCapacityValue p := by
  unfold C scalarCapacityValue biasedObjective beadPower
  simp only [mul_one]

theorem normalizeBias_eq_max {n : ℕ} (s : Fin n → ℝ) (i : Fin n) :
    normalizeBiasHet s i = max (s i) (1-s i) := by
  unfold normalizeBiasHet paramFlipHet
  by_cases h : s i < 1/2
  · simp only [h, decide_true, ite_true]
    exact (max_eq_right (by linarith)).symm
  · simp only [h, decide_false, Bool.false_eq_true, ite_false]
    have hh := le_of_not_gt h
    exact (max_eq_left (by linarith)).symm

theorem entropy_eq_matEntropy {I : Type*} [Fintype I] [DecidableEq I]
    {M : Matrix I I ℂ} (hM : M.IsHermitian) : entropy M = matEntropy hM := by
  unfold entropy matEntropy
  rw [dite_eq_left hM]
  have he : M * spectralMatrix hM Real.log = spectralMatrix hM (fun x => x * Real.log x) := by
    calc
      _ = spectralMatrix hM id * spectralMatrix hM Real.log := by rw [spectralMatrix_id]
      _ = _ := spectralMatrix_mul hM id Real.log
  rw [he,spectral_trace,Complex.re_sum]
  rfl

theorem coherentNats_eq_native {n : ℕ} (s : Fin n → ℝ) (ρ : Density n) :
    coherentNats s ρ = biasedCoherentNatsOnDensity s ρ := by
  unfold coherentNats biasedCoherentNatsOnDensity biasedCoherentNats
  have hB : outputB s ρ.val = (receiverHet s ρ.val : Matrix (Receive n) (Receive n) ℂ) :=
    (receiver_sumHet s ρ.val).symm
  have hE : outputE s ρ.val = (environmentHet s ρ.val : Matrix (Environment n) (Environment n) ℂ) :=
    (environment_sumHet s ρ.val).symm
  rw [hB,hE]
  exact congrArg₂ (fun b e : ℝ => b-e)
    (entropy_eq_matEntropy (receiver_psdHet s ρ.2.1).isHermitian)
    (entropy_eq_matEntropy (environment_psdHet s ρ.2.1).isHermitian)

theorem max_coherent_information_nats {n : ℕ} (s : Fin n → ℝ)
    (hs : ∀ i, s i ∈ Set.Icc (0:ℝ) 1) :
    IsGreatest (Set.range (coherentNats s))
      (∑ i, Real.log (C (max (s i) (1-s i)))) := by
  have h := weighted_physical_coherent_nats_maximum_all_closed s hs
  simp_rw [normalizeBias_eq_max, ← C_eq_scalarCapacityValue] at h
  have he : coherentNats s = biasedCoherentNatsOnDensity s := funext (coherentNats_eq_native s)
  rwa [he]

end AllParameterPlatypus

#print axioms AllParameterPlatypus.max_coherent_information_nats
#print axioms PlatypusV2.M4LiteralIntegralHeadline.platypus_v2_nearadd_manuscript_withProduct
#print axioms PlatypusV2.M4LiteralIntegralHeadline.platypus_v2_mixed_excess_lt_point002_bits
#print axioms PlatypusV2.M4ScalarMaximum.exists_plastic_root
#print axioms PlatypusV2.M4QutritProfile.qutritCoord_exists

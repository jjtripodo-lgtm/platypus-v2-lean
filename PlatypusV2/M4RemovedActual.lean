module
public import PlatypusV2.M4PhysicalSurvival
public import PhysicalHeterogeneousTensorEntropy

@[expose] public section

namespace PlatypusV2.M4RemovedActual
open Matrix HeterogeneousPlatypus PlatypusLocalBasis PlatypusBalancedDensityLocal
open PlatypusTraceExpVariational PlatypusPauliBlocks PlatypusOneSiteBudget
open PlatypusUnitaryEntropy PlatypusInertiaResolvent PlatypusEntropyShape
open PlatypusGibbsDensity PlatypusGibbsMarginal PlatypusSurvivingBlocks
open PlatypusConcreteBudget PlatypusBalancedLift PlatypusSiteInvariance
open PlatypusV2.M4PhysicalConditionals PlatypusV2.M4PhysicalGibbs
open PlatypusV2.M4ProjectorBasis PlatypusV2.M4PhysicalSurvival
open scoped ComplexOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem removed_budget_any_local_rotation
    {M : Matrix (ι × Bool) (ι × Bool) ℂ} (hM : M.PosDef) (hm : M.trace = 1)
    (V : Matrix Bool Bool ℂ) (hv : Vᴴ * V = 1)
    {p : ℝ} (hp : 1/2 ≤ p) (hp1 : p < 1)
    (hhalf : ∀ b, (siteBlocks (localLift V * M * (localLift V)ᴴ) b).trace.re = 1/2) :
    let hR := fun b => smul_hermitian (siteBlocks_hermitian
      (conjugate_herm (U := localLift V) hM.isHermitian) b) 2
    ∃ x : ℝ, p ≤ x ∧ x < 1 ∧ biasedGeom p hM ≤ x^p*(1-x)^(1-p) ∧
      Real.binEntropy x ≤ matEntropy hM.isHermitian -
        (matEntropy (hR false) + matEntropy (hR true))/2 := by
  let U : Matrix (ι × Bool) (ι × Bool) ℂ := localLift V
  let B := U * M * Uᴴ
  have hU : Uᴴ*U = 1 := by dsimp [U]; rw [lift_star,lift_mul,hv,lift_one]
  have hB := conjugate_pd hM hU (mul_eq_one_comm.mp hU)
  have hb : B.trace = 1 := (trace_conjugation M U hU).trans hm
  have hbE := entropy_unitary hM.isHermitian hB.isHermitian hU (mul_eq_one_comm.mp hU)
  have hbG := siteGeom_invariant V hv hM.isHermitian hB.isHermitian
  have hMarg : marginalSite B = V * marginalSite M * Vᴴ := siteMarginal_covariant V M
  have hMargE : matEntropy (marginalSite_posDef B hB).isHermitian =
      matEntropy (marginalSite_posDef M hM).isHermitian := by
    have hvM : (V * marginalSite M * Vᴴ).IsHermitian :=
      conjugate_herm (marginalSite_posDef M hM).isHermitian
    exact (entropy_congr _ hvM hMarg).trans
      (entropy_unitary (marginalSite_posDef M hM).isHermitian hvM hv (mul_eq_one_comm.mp hv))
  let hR := fun b => smul_hermitian (siteBlocks_hermitian hB.isHermitian b) 2
  let Δ := matEntropy hM.isHermitian - (matEntropy (hR false) + matEntropy (hR true))/2
  have hsmall := local_entropy_budget hB hb hhalf
  rw [hbE, hbG] at hsmall
  have hlarge := entropyDrop_le_marginal B hB hb hhalf
  rw [hbE, hMargE] at hlarge
  obtain ⟨ell, hell, hell1, hentr, hdiag⟩ := qubit_entropy_and_diagonal_cap
    (marginalSite M) (marginalSite_posDef M hM) ((marginalSite_trace M).trans hm)
  rw [hentr] at hlarge
  obtain ⟨x,hx,hx1,hxe,hG,hcost⟩ := scalar_entropy_transport_coordinate
    (z_positive (siteLogAvg_herm hM.isHermitian)) (siteGeom_half_of_density hM hm)
    hell hell1 hsmall hlarge
  change ∃ x : ℝ, p ≤ x ∧ x < 1 ∧ biasedGeom p hM ≤ x^p*(1-x)^(1-p) ∧ Real.binEntropy x ≤ Δ
  by_cases hpx : p ≤ x
  · exact ⟨x,hpx,hx1,
      physical_biased_gibbs_bound hp hp1.le (by linarith) hx1 M hM hG.le
        ((hdiag false).trans hxe),hcost⟩
  · refine ⟨p,le_rfl,hp1,biased_gibbs_domain hM hm (by linarith) hp1,?_⟩
    exact (Real.binEntropy_strictAntiOn.antitoneOn
      (show x ∈ Set.Icc (2⁻¹ : ℝ) 1 from ⟨by simpa only [one_div] using hx,hx1.le⟩)
      (show p ∈ Set.Icc (2⁻¹ : ℝ) 1 from ⟨by simpa only [one_div] using hp,hp1.le⟩)
      (le_of_lt (lt_of_not_ge hpx))).trans hcost

def fixedLabels : Bool ≃ Fin 2 := axisLabels 0 1 (by decide)

noncomputable def inResetBasis {κ : Type*} (ρ : Matrix (κ × Fin 2) (κ × Fin 2) ℂ) :
    Matrix (κ × Bool) (κ × Bool) ℂ :=
  let e := (Equiv.refl κ).prodCongr fixedLabels
  ρ.submatrix e e

theorem inResetBasis_posDef {κ : Type*}
    {ρ : Matrix (κ × Fin 2) (κ × Fin 2) ℂ} (hρ : ρ.PosDef) : (inResetBasis ρ).PosDef :=
  hρ.submatrix ((Equiv.refl κ).prodCongr fixedLabels).injective

noncomputable def outcomeBasis (U : Matrix (Fin 2) (Fin 2) ℂ) (e : Bool ≃ Fin 2) :
    Matrix Bool Bool ℂ := Uᴴ.submatrix e fixedLabels

theorem outcomeBasis_unitary {U : Matrix (Fin 2) (Fin 2) ℂ} (hU : Uᴴ * U = 1)
    (e : Bool ≃ Fin 2) : (outcomeBasis U e)ᴴ * outcomeBasis U e = 1 := by
  have hE : (outcomeBasis U e)ᴴ = U.submatrix fixedLabels e := by
    ext i j
    simp [outcomeBasis, Matrix.conjTranspose_apply]
  rw [hE]
  unfold outcomeBasis
  rw [submatrix_mul_equiv, mul_eq_one_comm.mp hU, submatrix_one_equiv]

theorem outcomeBasis_compression {κ : Type*} [Fintype κ] [DecidableEq κ]
    (ρ : Matrix (κ × Fin 2) (κ × Fin 2) ℂ)
    (U : Matrix (Fin 2) (Fin 2) ℂ) (e : Bool ≃ Fin 2) (t : Bool) :
    let V := outcomeBasis U e
    siteBlocks (localLift V * inResetBasis ρ * (localLift V)ᴴ) t =
      (basisEmbed U (e t))ᴴ * ρ * basisEmbed U (e t) := by
  ext i j
  simp [siteBlocks,lift_star,localLift,ite_mul,mul_ite,inResetBasis,outcomeBasis,
    fixedLabels,axisLabels,Matrix.mul_apply,Fintype.sum_prod_type,basisEmbed,
    Matrix.conjTranspose_apply]
  have hs (a f : Fin 2) : (∑ x : κ,
      (starRingEnd ℂ) (if x = i then U a (e t) else 0) * ρ (x,a) (j,f)) =
      (starRingEnd ℂ) (U a (e t)) * ρ (i,a) (j,f) := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro x _ hx
      simp [hx]
    · simp
  simp only [Finset.sum_add_distrib, hs]
  ring

theorem physical_removed_budget {κ : Type*} [Fintype κ] [DecidableEq κ] [Nonempty κ]
    {ρ : Matrix (κ × Fin 2) (κ × Fin 2) ℂ} (hρ : ρ.PosDef) (ht : ρ.trace = 1)
    {p : ℝ} (hp : 1/2 ≤ p) (hp1 : p < 1)
    (v : Bloch) (hv : ‖v‖ = 1)
    (hplus : (ρ * liftProjector v).trace.re = 1/2)
    (hminus : (ρ * liftProjector (-v)).trace.re = 1/2) :
    ∃ x : ℝ, p ≤ x ∧ x < 1 ∧ biasedGeom p (inResetBasis_posDef hρ) ≤ x^p*(1-x)^(1-p) ∧
      Real.binEntropy x ≤ matEntropy hρ.isHermitian -
        (matEntropy (normalizedConditional_posDef hρ v).isHermitian +
          matEntropy (normalizedConditional_posDef hρ (-v)).isHermitian)/2 := by
  obtain ⟨U,b,c,hbc,hU,hP,hM⟩ := projector_unitary_columns v hv
  let e := axisLabels b c hbc
  let V := outcomeBasis U e
  let B := localLift V * inResetBasis ρ * (localLift V)ᴴ
  have hc₀ : siteBlocks B false = (basisEmbed U b)ᴴ * ρ * basisEmbed U b :=
    outcomeBasis_compression ρ U e false
  have hc₁ : siteBlocks B true = (basisEmbed U c)ᴴ * ρ * basisEmbed U c :=
    outcomeBasis_compression ρ U e true
  let E := (Equiv.refl κ).prodCongr fixedLabels
  have hTrM : (inResetBasis ρ).trace = 1 := (trace_reindex ρ E).trans ht
  have hN₀ := normalizedConditional_eq_conditional hρ v hv hplus
  have hN₁ := normalizedConditional_eq_conditional hρ (-v) (by simpa using hv) hminus
  have he₀ : normalizedConditional ρ v = (2:ℝ) • siteBlocks B false := by
    rw [hN₀,conditional_eq_basis_compression ρ v hU b hP,hc₀]
    ext i j
    simp
  have he₁ : normalizedConditional ρ (-v) = (2:ℝ) • siteBlocks B true := by
    rw [hN₁,conditional_eq_basis_compression ρ (-v) hU c hM,hc₁]
    ext i j
    simp
  have htr₀ := normalizedConditional_trace hρ v
  have htr₁ := normalizedConditional_trace hρ (-v)
  rw [he₀,Matrix.trace_smul] at htr₀
  rw [he₁,Matrix.trace_smul] at htr₁
  have hhalf : ∀ b, (siteBlocks B b).trace.re = 1/2 := by
    intro b
    cases b
    · have h := congrArg Complex.re htr₀
      simp at h
      linarith
    · have h := congrArg Complex.re htr₁
      simp at h
      linarith
  obtain ⟨x,hx,hx1,hg,hs⟩ := removed_budget_any_local_rotation
    (inResetBasis_posDef hρ) hTrM V (outcomeBasis_unitary hU e) hp hp1 hhalf
  have hs₀ := entropy_congr (normalizedConditional_posDef hρ v).isHermitian
    (smul_hermitian (siteBlocks_hermitian
      (conjugate_herm (U := localLift V) (inResetBasis_posDef hρ).isHermitian) false) 2) he₀
  have hs₁ := entropy_congr (normalizedConditional_posDef hρ (-v)).isHermitian
    (smul_hermitian (siteBlocks_hermitian
      (conjugate_herm (U := localLift V) (inResetBasis_posDef hρ).isHermitian) true) 2) he₁
  have hS := entropy_reindex hρ.isHermitian E (inResetBasis_posDef hρ).isHermitian
  exact ⟨x,hx,hx1,hg,by rw [hs₀,hs₁,← hS]; exact hs⟩


theorem retained_qutrit_entropy_step_actual_removed
    {ρ : Raw ι} (hρ : ρ.PosDef) (ht : ρ.trace = 1)
    {p : ℝ} (hp : 1/2 ≤ p) (hp1 : p < 1)
    {fQ : ℝ → ℝ} (hf : Monotone fQ)
    (remaining : ℝ) (branchRemaining : Bloch → ℝ)
    (surviveRest : ∀ v : Bloch, ‖v‖ = 1 → inner ℝ (marginalBloch ρ) v = 0 →
      remaining ≤ (branchRemaining v + branchRemaining (-v))/2)
    (induction : ∀ v : Bloch, ‖v‖ = 1 → inner ℝ (marginalBloch ρ) v = 0 →
      fQ (physicalGibbs (normalizedConditional ρ v)) + branchRemaining v ≤
        matEntropy (normalizedConditional_posDef hρ v).isHermitian) :
    ∃ x ∈ Set.Icc p 1, beadPower p 1 x = biasedGeom p (inResetBasis_posDef hρ) ∧
      Real.binEntropy x + fQ (physicalGibbs (ρ.submatrix swapAxis swapAxis)) + remaining ≤
        matEntropy hρ.isHermitian := by
  have hp0 : 0 < p := by linarith
  let E := (Equiv.refl (ι × Fin 3)).prodCongr fixedLabels
  have htM : (inResetBasis ρ).trace = 1 := (trace_reindex ρ E).trans ht
  have hDom : biasedGeom p (inResetBasis_posDef hρ) ∈ Set.Icc 0 (p^p*(1-p)^(1-p)) :=
    ⟨(z_positive _).le, biased_gibbs_domain (inResetBasis_posDef hρ) htM hp0 hp1⟩
  have hq := bead_eq_exp_neg_entropy hp0 hp1
  simp only [beadPower,mul_one] at hq
  rw [hq] at hDom
  obtain ⟨x,hx,hEq⟩ := bead_preimage hp0 hp1 hDom
  refine ⟨x,hx,hEq,?_⟩
  apply retained_qutrit_entropy_step_actual_survival hρ ht hf remaining branchRemaining ?_
    surviveRest induction
  intro v hv hu
  have hplus : (ρ * liftProjector v).trace.re = 1/2 := by
    have h := born_bloch_linear ρ v
    rw [ht,Complex.one_re,hu,add_zero] at h
    linarith
  have hminus : (ρ * liftProjector (-v)).trace.re = 1/2 := by
    have h := born_bloch_linear ρ (-v)
    rw [ht,Complex.one_re,inner_neg_right,hu,neg_zero,add_zero] at h
    linarith
  obtain ⟨y,hy,hy1,hG,hS⟩ := physical_removed_budget hρ ht hp hp1 v hv hplus hminus
  have hyx : y ≤ x := by
    apply (biasedBead_strictAntiOn hp hp1).le_iff_ge hx ⟨hy,hy1.le⟩ |>.mp
    rw [hEq]
    simpa only [beadPower,mul_one] using hG
  exact (Real.binEntropy_strictAntiOn.antitoneOn
    (show y ∈ Set.Icc (2⁻¹ : ℝ) 1 from ⟨by linarith,hy1.le⟩)
    (show x ∈ Set.Icc (2⁻¹ : ℝ) 1 from ⟨by linarith [hx.1],hx.2⟩) hyx).trans hS

#print axioms retained_qutrit_entropy_step_actual_removed
#print axioms physical_removed_budget
#print axioms outcomeBasis_compression
#print axioms removed_budget_any_local_rotation
end PlatypusV2.M4RemovedActual

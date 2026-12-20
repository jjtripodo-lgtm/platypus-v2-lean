module
public import PlatypusV2.M4RemovedActual
public import PlatypusV2.M4QutritProfile

@[expose] public section
 
namespace PlatypusV2.M4RetainedQubitActual
open Matrix HeterogeneousPlatypus PlatypusComplementBasis PlatypusLocalBasis
open PlatypusBalancedLift PlatypusSurvivingBlocks PlatypusTwoSiteTransport PlatypusPauliBlocks
open PlatypusOneSiteBudget
open PlatypusV2.M4RemovedActual PlatypusV2.M4PhysicalSurvival
open PlatypusV2.M4PhysicalConditionals PlatypusV2.M4ProjectorBasis
open scoped ComplexOrder
variable {κ : Type*} [Fintype κ] [DecidableEq κ] [Nonempty κ]

omit [Fintype κ] [Nonempty κ] in
theorem swapped_localLift (V : Matrix Bool Bool ℂ) :
    (localLift V : Matrix ((κ × Bool) × Bool) ((κ × Bool) × Bool) ℂ).submatrix
      swapSites swapSites = restLift (localLift V) := by
  ext ⟨⟨i,b⟩,c⟩ ⟨⟨j,d⟩,f⟩
  simp [localLift,restLift,swapSites,Matrix.blockDiagonal_apply,Prod.ext_iff]
  split_ifs <;> simp_all

omit [Nonempty κ] in
theorem swapped_local_conjugation (V : Matrix Bool Bool ℂ)
    (M : Matrix ((κ × Bool) × Bool) ((κ × Bool) × Bool) ℂ) :
    (localLift V * M * (localLift V)ᴴ).submatrix swapSites swapSites =
      restLift (localLift V) * M.submatrix swapSites swapSites * (restLift (localLift V))ᴴ := by
  rw [← submatrix_mul_equiv _ _ swapSites swapSites swapSites,
    ← submatrix_mul_equiv _ _ swapSites swapSites swapSites,swapped_localLift]
  rw [show ((localLift V : Matrix ((κ × Bool) × Bool) ((κ × Bool) × Bool) ℂ)ᴴ).submatrix
      swapSites swapSites = ((localLift V : Matrix ((κ × Bool) × Bool) ((κ × Bool) × Bool) ℂ).submatrix
      swapSites swapSites)ᴴ by rfl,swapped_localLift]

omit [Fintype κ] [DecidableEq κ] [Nonempty κ] in
theorem swapSites_twice (B : Matrix ((κ × Bool) × Bool) ((κ × Bool) × Bool) ℂ) :
    (B.submatrix swapSites swapSites).submatrix swapSites swapSites = B := by
  ext ⟨⟨i,b⟩,c⟩ ⟨⟨j,d⟩,f⟩
  rfl

noncomputable def retainedQubitScore (p : ℝ)
    {ρ : Matrix ((κ × Bool) × Fin 2) ((κ × Bool) × Fin 2) ℂ} (hρ : ρ.PosDef) : ℝ :=
  biasedGeom p ((inResetBasis_posDef hρ).submatrix swapSites.injective)

theorem physical_retained_qubit_survival
    {ρ : Matrix ((κ × Bool) × Fin 2) ((κ × Bool) × Fin 2) ℂ}
    (hρ : ρ.PosDef) (v : Bloch) (hv : ‖v‖ = 1)
    (hplus : (ρ * liftProjector v).trace.re = 1/2)
    (hminus : (ρ * liftProjector (-v)).trace.re = 1/2)
    {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    retainedQubitScore p hρ ≤
      (biasedGeom p (normalizedConditional_posDef hρ v) +
        biasedGeom p (normalizedConditional_posDef hρ (-v)))/2 := by
  obtain ⟨U,b,c,hbc,hU,hP,hM⟩ := projector_unitary_columns v hv
  let e := axisLabels b c hbc
  let V := outcomeBasis U e
  let M := inResetBasis ρ
  let B := localLift V * M * (localLift V)ᴴ
  let M' := M.submatrix swapSites swapSites
  let B' := B.submatrix swapSites swapSites
  have hv' := outcomeBasis_unitary hU e
  have hW : (localLift V : Matrix (κ × Bool) (κ × Bool) ℂ)ᴴ * localLift V = 1 := by
    rw [lift_star,lift_mul,hv',lift_one]
  have hV : (localLift V : Matrix ((κ × Bool) × Bool) ((κ × Bool) × Bool) ℂ)ᴴ *
      localLift V = 1 := by rw [lift_star,lift_mul,hv',lift_one]
  have hM' := (inResetBasis_posDef hρ).submatrix swapSites.injective
  have hB := conjugate_pd (inResetBasis_posDef hρ) hV (mul_eq_one_comm.mp hV)
  have hB' := hB.submatrix swapSites.injective
  have hconj : B' = restLift (localLift V) * M' * (restLift (localLift V))ᴴ :=
    swapped_local_conjugation V M
  have hinv : biasedGeom p hB' = retainedQubitScore p hρ := by
    have hc := biasedGeom_rest_unitary p hM' hW
    exact (biasedGeom_congr p hB' _ hconj).trans hc
  have hh := surviving_biased_bound hp hp1 hB'
  rw [hinv] at hh
  have hf₀ : doubledBranch B' false = normalizedConditional ρ v := by
    unfold doubledBranch
    change (2:ℂ) • siteBlocks ((B.submatrix swapSites swapSites).submatrix swapSites swapSites)
      false = _
    rw [swapSites_twice]
    change (2:ℂ) • siteBlocks (localLift V * inResetBasis ρ * (localLift V)ᴴ) false = _
    rw [outcomeBasis_compression ρ U e false]
    exact ((normalizedConditional_eq_conditional hρ v hv hplus).trans
      (conditional_eq_basis_compression ρ v hU b hP)).symm
  have hf₁ : doubledBranch B' true = normalizedConditional ρ (-v) := by
    unfold doubledBranch
    change (2:ℂ) • siteBlocks ((B.submatrix swapSites swapSites).submatrix swapSites swapSites)
      true = _
    rw [swapSites_twice]
    change (2:ℂ) • siteBlocks (localLift V * inResetBasis ρ * (localLift V)ᴴ) true = _
    rw [outcomeBasis_compression ρ U e true]
    exact ((normalizedConditional_eq_conditional hρ (-v) (by simpa using hv) hminus).trans
      (conditional_eq_basis_compression ρ (-v) hU c hM)).symm
  rw [biasedGeom_congr p _ (normalizedConditional_posDef hρ v) hf₀,
    biasedGeom_congr p _ (normalizedConditional_posDef hρ (-v)) hf₁] at hh
  exact hh

#print axioms physical_retained_qubit_survival
end PlatypusV2.M4RetainedQubitActual

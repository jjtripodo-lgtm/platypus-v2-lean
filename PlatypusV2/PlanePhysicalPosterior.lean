module
public import PlatypusV2.PlanePosterior
public import PlatypusV2.PlaneSectorRecovery
public import PlatypusV2.PlanePhysicalFlagTrace

@[expose] public section

open BigOperators
open scoped ComplexOrder
namespace PlatypusV2.PlanePhysicalPosterior
open PlanePhysicalFlags PlaneFlagIdentification PlaneFlagMass PlaneOutsideFactor
open PlaneInsideSectors PlaneSectorDensity PlaneSectorRecovery PlanePhysicalFlagTrace
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {P Q : I → Type*} [∀ i, Fintype (P i)] [∀ i, Fintype (Q i)]
variable [∀ i, DecidableEq (P i)] [∀ i, DecidableEq (Q i)]

noncomputable def jointMass (ρ : Matrix (Inputs P) (Inputs P) ℂ) (lam : I → ℝ)
    (z y : I → Bool) : ℝ := sectorMass z ρ * kernel lam z y

noncomputable def flagMass (ρ : Matrix (Inputs P) (Inputs P) ℂ) (lam : I → ℝ) (y : I → Bool) : ℝ :=
  ∑ z, jointMass ρ lam z y

noncomputable def postMass (ρ : Matrix (Inputs P) (Inputs P) ℂ) (lam : I → ℝ)
    (z y : I → Bool) : ℝ := jointMass ρ lam z y / flagMass ρ lam y

omit [(i : I) → DecidableEq (P i)] in
theorem jointMass_nonneg {ρ : Matrix (Inputs P) (Inputs P) ℂ} (hρ : ρ.PosSemidef)
    {lam : I → ℝ} (hl : ∀ i, 0 ≤ lam i) (hl' : ∀ i, lam i ≤ 1) (z y : I → Bool) :
    0 ≤ jointMass ρ lam z y :=
  mul_nonneg (sectorMass_nonneg z hρ) (PlanePosterior.kernel_nonneg hl hl' z y)

omit [(i : I) → DecidableEq (P i)] in
theorem postMass_normalizes (ρ : Matrix (Inputs P) (Inputs P) ℂ) (lam : I → ℝ) (y : I → Bool)
    (hy : flagMass ρ lam y ≠ 0) : (∑ z, postMass ρ lam z y) = 1 := by
  rw [show (∑ z, postMass ρ lam z y) = flagMass ρ lam y / flagMass ρ lam y by
    unfold postMass flagMass
    rw [Finset.sum_div]]
  exact div_self hy

omit [(i : I) → DecidableEq (P i)] in
theorem postMass_times_flag {ρ : Matrix (Inputs P) (Inputs P) ℂ} (hρ : ρ.PosSemidef)
    {lam : I → ℝ} (hl : ∀ i, 0 ≤ lam i) (hl' : ∀ i, lam i ≤ 1) (z y : I → Bool) :
    flagMass ρ lam y * postMass ρ lam z y = jointMass ρ lam z y := by
  by_cases hy : flagMass ρ lam y = 0
  · have hle : jointMass ρ lam z y ≤ flagMass ρ lam y :=
      Finset.single_le_sum (fun i _ => jointMass_nonneg hρ hl hl' i y) (Finset.mem_univ z)
    have hz : jointMass ρ lam z y = 0 :=
      le_antisymm (hle.trans_eq hy) (jointMass_nonneg hρ hl hl' z y)
    simp [hy,hz]
  · unfold postMass
    field_simp

omit [(i : I) → DecidableEq (P i)] in
theorem postMass_infeasible_zero (ρ : Matrix (Inputs P) (Inputs P) ℂ) (lam : I → ℝ)
    (z y : I → Bool) (i : I) (hz : z i = true) (hy : y i = false) :
    postMass ρ lam z y = 0 := by
  have hk : kernel lam z y = 0 := by
    unfold kernel
    exact Finset.prod_eq_zero (f := fun j => localWeight (lam j) (z j) (y j))
      (Finset.mem_univ i) (by simp [localWeight,hz,hy])
  simp [postMass,jointMass,hk]

omit [(i : I) → DecidableEq (P i)] in
theorem posterior_sector_is_density {ρ : Matrix (Inputs P) (Inputs P) ℂ} (hρ : ρ.PosSemidef)
    {lam : I → ℝ} (z y : I → Bool) (hz : 0 < postMass ρ lam z y) :
    (normalized z ρ).PosSemidef ∧ (normalized z ρ).trace = 1 := by
  have hm0 := sectorMass_nonneg z hρ
  have hm : 0 < sectorMass z ρ := by
    by_contra! hh
    have hzero : sectorMass z ρ = 0 := le_antisymm hh hm0
    simp [postMass,jointMass,hzero] at hz
  exact ⟨normalized_psd z hρ,normalized_trace z hρ hm⟩

theorem physical_posterior_block (r t : ∀ i, Env (P i) (Q i) → ℂ) (lam : I → ℝ)
    (hl : ∀ i, 0 ≤ lam i) (hl' : ∀ i, lam i ≤ 1)
    (hr : ∀ i e, r i e * (starRingEnd ℂ) (r i e) =
      ((localWeight (lam i) false (!outside e) : ℝ) : ℂ)*t i e)
    (ρ : Matrix (Inputs P) (Inputs P) ℂ) (hρ : ρ.PosSemidef) (e f : Envs P Q) :
    tensorEnv r ρ e f =
      (∏ i, outsideEntry (t i) (e i) (f i)) * (flagMass ρ lam (insideFlag e) : ℂ) *
        ∑ z : I → Bool, (postMass ρ lam z (insideFlag e) : ℂ) *
          liftedSector t z (normalized z ρ) e f := by
  rw [physical_flag_sector_decomposition r t lam hr]
  simp_rw [actual_sector_normalization _ _ hρ]
  conv_rhs => rw [mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  conv_rhs => rw [←mul_assoc,←Complex.ofReal_mul,postMass_times_flag hρ hl hl']
  simp only [jointMass,Complex.ofReal_mul]
  ring

omit [(i : I) → DecidableEq (P i)] in
theorem postMass_nonneg {ρ : Matrix (Inputs P) (Inputs P) ℂ} (hρ : ρ.PosSemidef)
    {lam : I → ℝ} (hl : ∀ i, 0 ≤ lam i) (hl' : ∀ i, lam i ≤ 1) (z y : I → Bool) :
    0 ≤ postMass ρ lam z y := by
  apply div_nonneg (jointMass_nonneg hρ hl hl' z y)
  exact Finset.sum_nonneg (fun w _ => jointMass_nonneg hρ hl hl' w y)

theorem physical_posterior_mass (r : ∀ i, Env (P i) (Q i) → ℂ) (lam : I → ℝ)
    (hin : ∀ i, (∑ p : P i, r i (Sum.inl p) * (starRingEnd ℂ) (r i (Sum.inl p))) = (lam i : ℂ))
    (hout : ∀ i, (∑ q : Q i, r i (Sum.inr q) * (starRingEnd ℂ) (r i (Sum.inr q))) = ((1-lam i : ℝ) : ℂ))
    (ρ : Matrix (Inputs P) (Inputs P) ℂ) (hρ : ρ.PosSemidef) (y : I → Bool) :
    (∑ e : Envs P Q, if insideFlag e=y then tensorEnv r ρ e e else 0) =
      (flagMass ρ lam y : ℂ) := by
  classical
  rw [physical_flag_trace r lam hin hout]
  simp only [flagMass,jointMass,Complex.ofReal_sum,Complex.ofReal_mul]
  simp_rw [sectorMass_cast _ hρ,restricted_trace,Finset.sum_mul,ite_mul,zero_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  simp [mul_comm (ρ a a)]

#print axioms postMass_nonneg
#print axioms physical_posterior_mass
#print axioms postMass_normalizes
#print axioms postMass_infeasible_zero
#print axioms posterior_sector_is_density
#print axioms physical_posterior_block
end PlatypusV2.PlanePhysicalPosterior

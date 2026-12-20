module
public import PlatypusV2.PlaneSectorDensity
public import PlatypusV2.PlaneInsideSectors

@[expose] public section

open BigOperators
open scoped ComplexOrder
namespace PlatypusV2.PlaneSectorRecovery
open PlanePhysicalFlags PlaneOutsideFactor PlaneInsideSectors PlaneSectorDensity
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {P Q : I → Type*} [∀ i, Fintype (P i)] [∀ i, DecidableEq (P i)] [∀ i, DecidableEq (Q i)]

omit [(i : I) → DecidableEq (P i)] in
theorem sum_active_sector (z : I → Bool) (f : Inputs P → ℂ) :
    (∑ a : Inputs P, if activity a=z then f a else 0) =
      ∑ v : SectorIndex P z, f (encode z v) := by
  classical
  rw [← Finset.sum_filter]
  calc
    _ = ∑ a : Fiber P z, f a.1 :=
      Finset.sum_subtype (Finset.univ.filter (fun a : Inputs P => activity a=z))
        (fun a => Finset.mem_filter_univ a) f
    _ = _ := (Equiv.sum_comp (sectorEquiv z) (fun a => f a.1)).symm

/-- Coefficients of the inside lift expressed on the actual active tensor
basis, not on the padded input indices. -/
def liftedSector (t : ∀ i, Env (P i) (Q i) → ℂ) (z : I → Bool)
    (A : Matrix (SectorIndex P z) (SectorIndex P z) ℂ) (e f : Envs P Q) : ℂ :=
  ∑ u : SectorIndex P z, ∑ v : SectorIndex P z,
    (∏ i, insideEntry (t i) (e i) (f i) (encode z u i) (encode z v i))*A u v

theorem recovery_from_actual_sector (t : ∀ i, Env (P i) (Q i) → ℂ)
    (ρ : Matrix (Inputs P) (Inputs P) ℂ) (z : I → Bool) (e f : Envs P Q) :
    insideSector t ρ z e f = liftedSector t z (restricted z ρ) e f := by
  unfold insideSector liftedSector restricted
  have hh (a a' : Inputs P) :
      (if activity a=z ∧ activity a'=z then
        (∏ i, insideEntry (t i) (e i) (f i) (a i) (a' i))*ρ a a' else 0) =
        if activity a=z then
          (if activity a'=z then (∏ i, insideEntry (t i) (e i) (f i) (a i) (a' i))*ρ a a' else 0)
        else 0 := by
    by_cases h : activity a=z <;> simp [h]
  simp_rw [hh]
  have hsum (a : Inputs P) : (∑ a' : Inputs P, if activity a=z then
        (if activity a'=z then (∏ i, insideEntry (t i) (e i) (f i) (a i) (a' i))*ρ a a' else 0)
        else 0) =
      if activity a=z then
        ∑ a' : Inputs P, if activity a'=z then (∏ i, insideEntry (t i) (e i) (f i) (a i) (a' i))*ρ a a' else 0
      else 0 := by
    by_cases h : activity a=z <;> simp [h]
  simp_rw [hsum, sum_active_sector]
  rfl

theorem liftedSector_real_smul (t : ∀ i, Env (P i) (Q i) → ℂ) (z : I → Bool) (p : ℝ)
    (A : Matrix (SectorIndex P z) (SectorIndex P z) ℂ) (e f : Envs P Q) :
    liftedSector t z (p • A) e f = (p : ℂ)*liftedSector t z A e f := by
  simp only [liftedSector,Matrix.smul_apply,Complex.real_smul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  ring

/-- The physical inside block is a weighted lift of actual trace-normalized
PSD sector states. For zero weight the normalized matrix is simply zero
and is never used as a positive-mass density matrix. -/
theorem actual_sector_normalization (t : ∀ i, Env (P i) (Q i) → ℂ)
    (ρ : Matrix (Inputs P) (Inputs P) ℂ) (hρ : ρ.PosSemidef)
    (z : I → Bool) (e f : Envs P Q) :
    insideSector t ρ z e f =
      (sectorMass z ρ : ℂ)*liftedSector t z (normalized z ρ) e f := by
  rw [recovery_from_actual_sector,← sector_mass_rescale z hρ,liftedSector_real_smul]

#print axioms recovery_from_actual_sector
#print axioms actual_sector_normalization
end PlatypusV2.PlaneSectorRecovery

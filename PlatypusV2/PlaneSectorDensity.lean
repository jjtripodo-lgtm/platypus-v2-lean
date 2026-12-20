module
public import PlatypusV2.PlaneSectorDensityIndex
public import Mathlib.LinearAlgebra.Matrix.PosDef

@[expose] public section

open Matrix BigOperators
open scoped ComplexOrder Matrix
namespace PlatypusV2.PlaneSectorDensity
open PlanePhysicalFlags
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {P : I → Type*} [∀ i, Fintype (P i)] [∀ i, DecidableEq (P i)]

omit [Fintype I] [DecidableEq I] [(i : I) → Fintype (P i)] [(i : I) → DecidableEq (P i)] in
theorem restricted_psd (z : I → Bool) {ρ : Matrix (Inputs P) (Inputs P) ℂ}
    (hρ : ρ.PosSemidef) : (restricted z ρ).PosSemidef := hρ.submatrix (encode z)

noncomputable def sectorMass (z : I → Bool) (ρ : Matrix (Inputs P) (Inputs P) ℂ) : ℝ :=
  (restricted z ρ).trace.re

omit [(i : I) → DecidableEq (P i)] in
theorem sectorMass_nonneg (z : I → Bool) {ρ : Matrix (Inputs P) (Inputs P) ℂ}
    (hρ : ρ.PosSemidef) : 0 ≤ sectorMass z ρ :=
  (Complex.nonneg_iff.mp (restricted_psd z hρ).trace_nonneg).1

omit [(i : I) → DecidableEq (P i)] in
theorem sectorMass_cast (z : I → Bool) {ρ : Matrix (Inputs P) (Inputs P) ℂ}
    (hρ : ρ.PosSemidef) : (sectorMass z ρ : ℂ) = (restricted z ρ).trace := by
  exact Complex.ext rfl (Complex.nonneg_iff.mp (restricted_psd z hρ).trace_nonneg).2

omit [(i : I) → DecidableEq (P i)] in
theorem null_sector_is_zero (z : I → Bool) {ρ : Matrix (Inputs P) (Inputs P) ℂ}
    (hρ : ρ.PosSemidef) (hz : sectorMass z ρ = 0) : restricted z ρ = 0 := by
  classical
  let A := restricted z ρ
  have hA : A.PosSemidef := restricted_psd z hρ
  have htr : A.trace = 0 := by
    change (restricted z ρ).trace = 0
    rw [← sectorMass_cast z hρ,hz,Complex.ofReal_zero]
  have hsum : (∑ i, (A i i).re) = 0 := by
    have hh := congrArg Complex.re htr
    simpa [Matrix.trace,Matrix.diag,map_sum Complex.reAddGroupHom] using hh
  have hd (j : SectorIndex P z) : A j j = 0 := by
    have hn (i : SectorIndex P z) : 0 ≤ (A i i).re :=
      (Complex.nonneg_iff.mp (hA.diag_nonneg (i := i))).1
    have hj := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hn i)).mp hsum j
      (Finset.mem_univ j)
    apply Complex.ext
    · simpa using hj
    · simpa using (Complex.nonneg_iff.mp (hA.diag_nonneg (i := j))).2.symm
  change A = 0
  apply Matrix.ext
  intro i j
  let v : SectorIndex P z → ℂ := Pi.single j 1
  have hstar : star v = v := by
    funext k
    by_cases hk : k = j
    · subst k
      simp [v]
    · simp [v,hk]
  have hv : star v ⬝ᵥ A *ᵥ v = 0 := by
    rw [hstar]
    change Pi.single j (1:ℂ) ⬝ᵥ A *ᵥ Pi.single j 1 = 0
    rw [Matrix.mulVec_single_one,single_dotProduct,one_mul]
    exact hd j
  have hh := congrFun (hA.dotProduct_mulVec_zero_iff.mp hv) i
  simpa [v,Matrix.mulVec_single_one] using hh

noncomputable def normalized (z : I → Bool) (ρ : Matrix (Inputs P) (Inputs P) ℂ) :
    Matrix (SectorIndex P z) (SectorIndex P z) ℂ :=
  ((sectorMass z ρ)⁻¹ : ℝ) • restricted z ρ

omit [(i : I) → DecidableEq (P i)] in
theorem normalized_psd (z : I → Bool) {ρ : Matrix (Inputs P) (Inputs P) ℂ}
    (hρ : ρ.PosSemidef) : (normalized z ρ).PosSemidef :=
  (restricted_psd z hρ).smul (inv_nonneg.mpr (sectorMass_nonneg z hρ))

omit [(i : I) → DecidableEq (P i)] in
theorem normalized_trace (z : I → Bool) {ρ : Matrix (Inputs P) (Inputs P) ℂ}
    (hρ : ρ.PosSemidef) (hz : 0 < sectorMass z ρ) : (normalized z ρ).trace = 1 := by
  rw [normalized,Matrix.trace_smul,← sectorMass_cast z hρ]
  change ((sectorMass z ρ)⁻¹ : ℝ) • (sectorMass z ρ : ℂ) = 1
  rw [Complex.real_smul]
  exact_mod_cast (inv_mul_cancel₀ hz.ne')

omit [(i : I) → DecidableEq (P i)] in
theorem sector_mass_rescale (z : I → Bool) {ρ : Matrix (Inputs P) (Inputs P) ℂ}
    (hρ : ρ.PosSemidef) :
    sectorMass z ρ • normalized z ρ = restricted z ρ := by
  by_cases hz : sectorMass z ρ = 0
  · simp [hz,null_sector_is_zero z hρ hz]
  · rw [normalized,smul_smul,mul_inv_cancel₀ hz,one_smul]

omit [(i : I) → DecidableEq (P i)] in
theorem sectorMass_sum {ρ : Matrix (Inputs P) (Inputs P) ℂ}
    (hρ : ρ.PosSemidef) (ht : ρ.trace = 1) : (∑ z : I → Bool, sectorMass z ρ) = 1 := by
  have h : (∑ z : I → Bool, (sectorMass z ρ : ℂ)) = 1 := by
    simp_rw [sectorMass_cast _ hρ, restricted_trace]
    rw [Finset.sum_comm]
    simpa [Matrix.trace, Matrix.diag] using ht
  have hr := congrArg Complex.re h
  simpa [map_sum Complex.reAddGroupHom] using hr

#print axioms sectorMass_sum
#print axioms restricted_psd
#print axioms null_sector_is_zero
#print axioms normalized_psd
#print axioms normalized_trace
#print axioms sector_mass_rescale
end PlatypusV2.PlaneSectorDensity

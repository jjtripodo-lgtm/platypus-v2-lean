module
public import PlatypusV2.M4QutritGibbsDomain
public import PhysicalHeterogeneousTensorFlow

@[expose] public section
namespace PlatypusV2.M4QutritThermal
open Matrix PlatypusV2.M4PhysicalGibbs PlatypusV2.M4QutritGibbsDomain
open PlatypusThermalSite PlatypusThermalWeight PlatypusGibbsDensity
open PlatypusTraceExpVariational PlatypusMatrixLogWeights PlatypusOneSiteBudget
open PlatypusInertiaResolvent
open scoped ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

omit [Fintype ι] [Nonempty ι] in
theorem flatExpect_affine (A : Matrix (ι × Fin 3) (ι × Fin 3) ℂ) (c d : ℝ) :
    flatExpect ((c : ℂ) • A + (d : ℂ) • 1) =
      (c : ℂ) • flatExpect A + (d : ℂ) • 1 := by
  ext i j
  by_cases he : i=j
  · subst j
    simp [flatExpect, Fin.sum_univ_three]
    ring
  · simp [flatExpect, he, Prod.ext_iff, Fin.sum_univ_three]
    ring

theorem qutrit_gibbs_geom_ratio {H : Matrix (ι × Fin 3) (ι × Fin 3) ℂ}
    (hH : H.IsHermitian) (r : ℝ) :
    let B := smul_hermitian hH (1/r)
    let A := smul_hermitian (flatExpect_hermitian hH) (1/r)
    physicalGibbs (gibbs B) = (matExp A).trace.re / (matExp B).trace.re := by
  dsimp only
  let B := smul_hermitian hH (1/r)
  let A := smul_hermitian (flatExpect_hermitian hH) (1/r)
  let σ := gibbs B
  have hσ := gibbs_pd B
  let d := -Real.log (matExp B).trace.re
  have hD : (((1/r : ℝ) : ℂ) • flatExpect H + (d : ℂ) • (1 : Matrix ι ι ℂ)).IsHermitian :=
    A.add (smul_hermitian Matrix.isHermitian_one d)
  have hEq : flatExpect (spectralMatrix hσ.isHermitian Real.log) =
      ((1/r : ℝ) : ℂ) • flatExpect H + (d : ℂ) • (1 : Matrix ι ι ℂ) := by
    change flatExpect (spectralMatrix (gibbs_pd B).isHermitian Real.log) = _
    rw [gibbs_log]
    change flatExpect (((1/r : ℝ) : ℂ) • H - (Real.log (matExp B).trace.re : ℂ) • 1) = _
    rw [sub_eq_add_neg, ← neg_smul, ← Complex.ofReal_neg]
    exact flatExpect_affine H _ _
  change physicalGibbs σ = _
  rw [physicalGibbs_eq_matrix_formula hσ,traceExp_congr _ hD hEq,real_traceExp_shift A d hD]
  unfold d
  rw [Real.exp_neg,Real.exp_log (z_positive B)]
  change (matExp B).trace.re⁻¹ * (matExp A).trace.re = (matExp A).trace.re / (matExp B).trace.re
  exact mul_comm _ _

theorem qutrit_gibbs_softTop {H : Matrix (ι × Fin 3) (ι × Fin 3) ℂ}
    (hH : H.IsHermitian) (r : ℝ) :
    thermalWeight (flatExpect_hermitian hH) r =
      thermalWeight hH r * (physicalGibbs (gibbs (smul_hermitian hH (1/r))))^r := by
  rw [qutrit_gibbs_geom_ratio hH r]
  unfold thermalWeight
  rw [Real.div_rpow (z_positive _).le (z_positive _).le,
    mul_div_cancel₀ _ (Real.rpow_pos_of_pos (z_positive _) _).ne']

#print axioms qutrit_gibbs_geom_ratio
#print axioms qutrit_gibbs_softTop
end PlatypusV2.M4QutritThermal

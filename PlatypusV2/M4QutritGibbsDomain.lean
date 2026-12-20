module
public import PlatypusV2.M4RetainedDPI

@[expose] public section
namespace PlatypusV2.M4QutritGibbsDomain
open Matrix PlatypusV2.M4PhysicalGibbs PlatypusV2.M4RetainedDPI
open PlatypusGibbsDensity PlatypusTraceExpVariational PlatypusMatrixLogWeights
open PlatypusFrenkelEntropy PlatypusHockeyTriangle
open scoped ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

omit [Fintype ι] [Nonempty ι] in
theorem flatExpect_one : flatExpect (1 : Matrix (ι × Fin 3) (ι × Fin 3) ℂ) = 1 := by
  ext i j
  by_cases he : i=j
  · subst j
    norm_num [flatExpect,Fin.sum_univ_three]
  · simp [flatExpect,he,Prod.ext_iff]

theorem physicalGibbs_domain {A : Matrix (ι × Fin 3) (ι × Fin 3) ℂ}
    (hA : A.PosDef) (ht : A.trace = 1) : physicalGibbs A ∈ Set.Ioc 0 (1/3) := by
  let H := flatExpect (spectralMatrix hA.isHermitian Real.log)
  have hH : H.IsHermitian := by
    apply flatExpect_hermitian
    rw [← cfc_eq_spectralMatrix]
    exact (cfc_predicate Real.log A).isHermitian
  let W := gibbs hH
  have hw : W.PosDef := gibbs_pd _
  have hwt : W.trace = 1 := gibbs_trace _
  have hl : (uniformLift W).PosDef := uniformLift_pd hw
  have hlt : (uniformLift W).trace = 1 := by
    have he := uniformLift_pair W (1 : Matrix (ι × Fin 3) (ι × Fin 3) ℂ)
    rw [flatExpect_one,mul_one,mul_one,hwt] at he
    exact he
  have hh := relEntropy_nonneg hl.posSemidef hA
  unfold relEntropy at hh
  rw [uniformLift_relativeEntropy hw hwt hA, hlt, ht] at hh
  have hg := gibbs_attain hH
  change (W * H).trace.re + matEntropy hw.isHermitian = _ at hg
  have hG : physicalGibbs A = (matExp hH).trace.re := physicalGibbs_eq_matrix_formula hA
  have hG0 : 0 < physicalGibbs A := hG.symm ▸ z_positive hH
  rw [← hG] at hg
  have hlog : Real.log (physicalGibbs A) ≤ Real.log (1/3) := by
    rw [one_div,Real.log_inv]
    change 0 ≤ -(matEntropy hw.isHermitian + (W * H).trace.re) - Real.log 3 -
      (1 : ℂ).re + (1 : ℂ).re at hh
    linarith
  exact ⟨hG0,(Real.log_le_log_iff hG0 (by norm_num)).mp hlog⟩

#print axioms physicalGibbs_domain
end PlatypusV2.M4QutritGibbsDomain

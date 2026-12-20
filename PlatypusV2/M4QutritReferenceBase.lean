module
public import PlatypusV2.M4UniformSpectrum
public import PlatypusV2.M4GibbsScalar

@[expose] public section

namespace PlatypusV2.M4QutritReferenceBase
open Matrix Finset PlatypusV2.M4UniformSpectrum PlatypusV2.M4GibbsScalar
open PlatypusV2.M4GroupedSpectrum PlatypusV2.M4QutritProfile PlatypusV2.M4RetainedDPI
open PlatypusV2.M4PhysicalGibbs PlatypusV2.M4TraceRearrangement
open PlatypusMatrixLogWeights PlatypusTraceExpVariational PlatypusGibbsDensity
open scoped ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem qutrit_with_reference_entropy {ρ : Matrix (ι × Fin 3) (ι × Fin 3) ℂ}
    (hρ : ρ.PosDef) (ht : ρ.trace = 1) :
    fQ (physicalGibbs ρ) ≤ matEntropy hρ.isHermitian := by
  classical
  let s := orderedSlots (ι := ι)
  let e := s.symm
  let lams := fun j q => hρ.isHermitian.eigenvalues₀ (e (j,q))
  have hLams (j q) : 0 < lams j q := sorted_pos hρ (e (j,q))
  have hLt (j) : Antitone (lams j) := by
    intro a b hab
    apply hρ.isHermitian.eigenvalues₀_antitone
    change (e (j,a)).val ≤ (e (j,b)).val
    change a.val+3*j.val ≤ b.val+3*j.val
    omega
  have hts : ∑ j, ∑ q, lams j q = 1 := by
    exact (Fintype.sum_prod_type (fun z => hρ.isHermitian.eigenvalues₀ (e z))).symm.trans
      ((e.sum_comp hρ.isHermitian.eigenvalues₀).trans (sorted_mass hρ.isHermitian ht))
  let L := spectralMatrix hρ.isHermitian Real.log
  let H := flatExpect L
  have hH : H.IsHermitian := by
    apply flatExpect_hermitian
    dsimp [L]
    rw [← cfc_eq_spectralMatrix]
    exact (cfc_predicate Real.log ρ).isHermitian
  let W := gibbs hH
  have hW : W.PosDef := gibbs_pd _
  have hWt : W.trace = 1 := gibbs_trace _
  let w := hW.isHermitian.eigenvalues₀
  let a := fun j => (Real.log (lams j 0)+Real.log (lams j 1)+Real.log (lams j 2))/3
  have hTr : (W * H).trace.re ≤ ∑ j, w j*a j := by
    have hr := hermitian_trace_rearrangement (uniformLift_pd hW).isHermitian hρ.isHermitian
      Real.log (fun i hi j hj hij => by
        obtain ⟨i,hi,rfl⟩ := hi
        obtain ⟨j,hj,rfl⟩ := hj
        exact Real.log_le_log (sorted_pos hρ i) hij)
    rw [uniformLift_spectrum_sorted hW,uniformLift_pair] at hr
    change (W * H).trace.re ≤ _ at hr
    apply hr.trans_eq
    rw [← e.sum_comp (fun i =>
      (hW.isHermitian.eigenvalues₀ (s i).1 / 3) * Real.log (hρ.isHermitian.eigenvalues₀ i))]
    rw [Fintype.sum_prod_type]
    apply sum_congr rfl
    intro j _
    simp only [Fin.sum_univ_three,s,e,Equiv.apply_symm_apply,a,lams,w]
    ring
  have hGibbs := gibbs_attain hH
  have hG : physicalGibbs ρ = (matExp hH).trace.re := physicalGibbs_eq_matrix_formula hρ
  have hweights := sorted_mass hW.isHermitian hWt
  have hEnt := sorted_matEntropy hW.isHermitian
  have hsv := scalar_gibbs_bound w a (sorted_pos hW) hweights
  change (W * H).trace.re + matEntropy hW.isHermitian = _ at hGibbs
  rw [hEnt,← hG] at hGibbs
  have hLog : Real.log (physicalGibbs ρ) ≤ Real.log (∑ j, Real.exp (a j)) := by linarith
  have hG0 : 0<physicalGibbs ρ := hG.symm ▸ z_positive hH
  have hG1 : 0 < ∑ j, Real.exp (a j) := sum_pos (fun j _ => Real.exp_pos _) univ_nonempty
  have hBound := (Real.log_le_log_iff hG0 hG1).mp hLog
  simp only [a,triple_geometric_log (hLams _ 0) (hLams _ 1) (hLams _ 2)] at hBound
  apply (fQ_monotone hBound).trans
  have hg := grouped_spectrum_entropy lams hLams hLt hts
  rw [sorted_matEntropy]
  apply hg.trans_eq
  exact (Fintype.sum_prod_type
    (fun z => Real.negMulLog (hρ.isHermitian.eigenvalues₀ (e z)))).symm.trans
      (e.sum_comp (fun i => Real.negMulLog (hρ.isHermitian.eigenvalues₀ i)))

#print axioms qutrit_with_reference_entropy
end PlatypusV2.M4QutritReferenceBase

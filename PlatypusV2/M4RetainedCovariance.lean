module
public import PlatypusV2.M4RetainedDPI
public import PlatypusSurvivingBlocks

@[expose] public section

namespace PlatypusV2.M4RetainedCovariance
open Matrix PlatypusV2.M4PhysicalGibbs
open PlatypusMatrixLogWeights PlatypusTraceExpVariational PlatypusUnitaryEntropy
open PlatypusPauliBlocks PlatypusOneSiteBudget
open scoped ComplexOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem flatExpect_sandwich (U : Matrix ι ι ℂ) (L : Matrix (ι × Fin 3) (ι × Fin 3) ℂ) :
    let V := blockDiagonal (fun _ : Fin 3 => U)
    flatExpect (V * L * Vᴴ) = U * flatExpect L * Uᴴ := by
  dsimp only
  ext i j
  have hentry (q : Fin 3) :
      (blockDiagonal (fun _ : Fin 3 => U) * L * (blockDiagonal (fun _ : Fin 3 => U))ᴴ)
        (i,q) (j,q) = ∑ k, (∑ l, U i l * L (l,q) (k,q)) * Uᴴ k j := by
    simp [Matrix.mul_apply,Fintype.sum_prod_type,Matrix.blockDiagonal_apply]
  simp only [flatExpect, hentry, Matrix.mul_apply]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  ring

theorem physicalGibbs_ref_unitary (U : Matrix ι ι ℂ) (hu : Uᴴ * U = 1)
    {A : Matrix (ι × Fin 3) (ι × Fin 3) ℂ} (hA : A.PosDef) :
    let V := blockDiagonal (fun _ : Fin 3 => U)
    physicalGibbs (V * A * Vᴴ) = physicalGibbs A := by
  dsimp only
  let V := blockDiagonal (fun _ : Fin 3 => U)
  have hv : Vᴴ * V = 1 := by
    dsimp [V]
    rw [blockDiagonal_conjTranspose, ← blockDiagonal_mul]
    simp only [hu]
    exact blockDiagonal_one
  have hB := conjugate_pd (U := V) hA hv (mul_eq_one_comm.mp hv)
  rw [physicalGibbs_eq_matrix_formula hA, physicalGibbs_eq_matrix_formula hB]
  let L := spectralMatrix hA.isHermitian Real.log
  have hL : L.IsHermitian := by
    dsimp [L]
    rw [← cfc_eq_spectralMatrix]
    exact (cfc_predicate Real.log A).isHermitian
  let H := flatExpect L
  have hH : H.IsHermitian := flatExpect_hermitian hL
  have hE : flatExpect (spectralMatrix hB.isHermitian Real.log) = U * H * Uᴴ := by
    rw [spectral_conjugation hA.isHermitian hB.isHermitian _ hv (mul_eq_one_comm.mp hv)]
    exact flatExpect_sandwich U L
  rw [PlatypusOneSiteBudget.traceExp_congr _ (conjugate_herm hH) hE]
  exact congrArg Complex.re (trace_exp_unitary hH _ hu (mul_eq_one_comm.mp hu))

theorem physicalGibbs_ref_reindex {κ : Type*} [Fintype κ] [DecidableEq κ]
    (e : κ ≃ ι) {A : Matrix (ι × Fin 3) (ι × Fin 3) ℂ} (hA : A.PosDef) :
    let E := e.prodCongr (Equiv.refl (Fin 3))
    physicalGibbs (A.submatrix E E) = physicalGibbs A := by
  dsimp only
  let E := e.prodCongr (Equiv.refl (Fin 3))
  have hB := hA.submatrix E.injective
  rw [physicalGibbs_eq_matrix_formula hA, physicalGibbs_eq_matrix_formula hB]
  let H := flatExpect (spectralMatrix hA.isHermitian Real.log)
  have hH : H.IsHermitian := by
    apply flatExpect_hermitian
    rw [← cfc_eq_spectralMatrix]
    exact (cfc_predicate Real.log A).isHermitian
  have hEq : flatExpect (spectralMatrix hB.isHermitian Real.log) = H.submatrix e e := by
    rw [PlatypusSurvivingBlocks.spectral_reindex hA.isHermitian E hB.isHermitian]
    rfl
  rw [traceExp_congr _ (hH.submatrix e) hEq]
  unfold matExp
  rw [PlatypusSurvivingBlocks.spectral_reindex hH e (hH.submatrix e)]
  exact congrArg Complex.re (e.sum_comp (fun i => spectralMatrix hH Real.exp i i))

#print axioms physicalGibbs_ref_reindex
#print axioms flatExpect_sandwich
#print axioms physicalGibbs_ref_unitary
end PlatypusV2.M4RetainedCovariance

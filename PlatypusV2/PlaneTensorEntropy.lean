module
public import PlatypusV2.M4SpectralEntropy
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.LinearAlgebra.Matrix.Kronecker

@[expose] public section

open Matrix BigOperators
open scoped Kronecker ComplexOrder
namespace PlatypusV2.PlaneTensorEntropy
open TriangleMatrixEntropy M4SpectralEntropy
variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

theorem entropy_product_spectrum {A : Matrix X X ℂ} {B : Matrix Y Y ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hAB : (A ⊗ₖ B).PosSemidef) :
    entropy _ hAB = ∑ i : X × Y, Real.negMulLog (hA.1.eigenvalues i.1 * hB.1.eigenvalues i.2) := by
  let U := star hA.1.eigenvectorUnitary
  let V := star hB.1.eigenvectorUnitary
  let W : unitary (Matrix (X × Y) (X × Y) ℂ) :=
    ⟨(U : Matrix X X ℂ) ⊗ₖ (V : Matrix Y Y ℂ), kronecker_mem_unitary U.property V.property⟩
  have hprod : Unitary.conjStarAlgAut ℂ _ W (A ⊗ₖ B) =
      (Unitary.conjStarAlgAut ℂ _ U A) ⊗ₖ (Unitary.conjStarAlgAut ℂ _ V B) := by
    simp only [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose]
    change ((U : Matrix X X ℂ) ⊗ₖ (V : Matrix Y Y ℂ)) * (A ⊗ₖ B) *
      ((U : Matrix X X ℂ) ⊗ₖ (V : Matrix Y Y ℂ))ᴴ = _
    rw [Matrix.conjTranspose_kronecker, Matrix.mul_kronecker_mul, Matrix.mul_kronecker_mul]
  have hdiag : Unitary.conjStarAlgAut ℂ _ W (A ⊗ₖ B) =
      diagonal (fun i : X × Y => ((hA.1.eigenvalues i.1 * hB.1.eigenvalues i.2 : ℝ) : ℂ)) := by
    rw [hprod]
    change (Unitary.conjStarAlgAut ℂ _ (star hA.1.eigenvectorUnitary) A) ⊗ₖ
      (Unitary.conjStarAlgAut ℂ _ (star hB.1.eigenvectorUnitary) B) = _
    rw [hA.1.conjStarAlgAut_star_eigenvectorUnitary, hB.1.conjStarAlgAut_star_eigenvectorUnitary,
      Matrix.diagonal_kronecker_diagonal]
    simp only [Complex.ofReal_mul]
    rfl
  exact entropy_of_diagonalization hAB W _ hdiag

theorem entropy_tensor_density {A : Matrix X X ℂ} {B : Matrix Y Y ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hAB : (A ⊗ₖ B).PosSemidef)
    (ha : A.trace = 1) (hb : B.trace = 1) :
    entropy _ hAB = entropy _ hA + entropy _ hB := by
  have ca := congrArg Complex.re (hA.1.trace_eq_sum_eigenvalues.symm.trans ha)
  have cb := congrArg Complex.re (hB.1.trace_eq_sum_eigenvalues.symm.trans hb)
  have ha' : (∑ i, hA.1.eigenvalues i) = 1 := by
    simpa [map_sum Complex.reAddGroupHom] using ca
  have hb' : (∑ i, hB.1.eigenvalues i) = 1 := by
    simpa [map_sum Complex.reAddGroupHom] using cb
  rw [entropy_product_spectrum hA hB hAB]
  simp only [Real.negMulLog_mul, Fintype.sum_prod_type, Finset.sum_add_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum, hb', one_mul, entropy]
  rw [ha', one_mul]

#print axioms entropy_product_spectrum
#print axioms entropy_tensor_density
end PlatypusV2.PlaneTensorEntropy

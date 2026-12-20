module
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Tactic.Ring
public import PlatypusV2.TriangleSpectralJensen

@[expose] public section

namespace PlatypusV2.TriangleMatrixEntropy
open scoped Matrix ComplexOrder BigOperators
open Matrix Unitary
open TriangleSpectralJensen
variable {X : Type*} [Fintype X] [DecidableEq X]

/-- A unitary-basis change induces a classical bistochastic matrix. -/
def weight (U : unitary (Matrix X X ℂ)) (i j : X) : ℝ :=
  Complex.normSq ((U : Matrix X X ℂ) i j)

theorem weight_nonneg (U : unitary (Matrix X X ℂ)) (i j : X) :
    0 ≤ weight U i j := Complex.normSq_nonneg _

private theorem complex_re_sum {I : Type*} [Fintype I] (f : I → ℂ) :
    (∑ i, f i).re = ∑ i, (f i).re := by
  exact map_sum Complex.reAddGroupHom _ _

theorem weight_row (U : unitary (Matrix X X ℂ)) (i : X) :
    ∑ j, weight U i j = 1 := by
  have h := congrArg (fun M : Matrix X X ℂ => (M i i).re) (Unitary.coe_mul_star_self U)
  simpa [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
    complex_re_sum, Complex.mul_conj, weight] using h

theorem weight_col (U : unitary (Matrix X X ℂ)) (j : X) :
    ∑ i, weight U i j = 1 := by
  have h := congrArg (fun M : Matrix X X ℂ => (M j j).re) (Unitary.coe_star_mul_self U)
  simpa [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
    complex_re_sum, Complex.mul_conj, mul_comm, weight] using h

theorem diagonal_of_conjugate (U : unitary (Matrix X X ℂ)) (x : X → ℝ) (i : X) :
    ((conjStarAlgAut ℂ _ U (Matrix.diagonal fun j => (x j : ℂ))) i i).re =
      ∑ j, weight U i j * x j := by
  simp only [Unitary.conjStarAlgAut_apply, Matrix.mul_apply,
    Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, complex_re_sum]
  -- Regroup to let the diagonal matrix kill the inner index.
  simp only [Matrix.diagonal_apply, mul_ite, mul_zero]
  simp
  apply Finset.sum_congr rfl
  intro j _
  simp only [weight, Complex.normSq_apply]
  ring

private theorem diagonal_basis_change
    (U : unitary (Matrix X X ℂ)) {M : Matrix X X ℂ} (hM : M.IsHermitian) (i : X) :
    ((conjStarAlgAut ℂ _ U M) i i).re =
      ∑ j, weight (U * hM.eigenvectorUnitary) i j * hM.eigenvalues j := by
  conv_lhs => rw [hM.spectral_theorem]
  rw [← Unitary.conjStarAlgAut_mul_apply]
  exact diagonal_of_conjugate _ _ _

/-- Entropy of a positive semidefinite matrix via its real spectrum. -/
noncomputable def entropy (M : Matrix X X ℂ) (hM : M.PosSemidef) : ℝ :=
  ∑ i, Real.negMulLog (hM.1.eigenvalues i)

/-- Von Neumann entropy concavity, with arbitrary finite ensemble and proved
by two scalar Jensen passes; no matrix-concavity hypothesis. -/
theorem entropy_concave {E : Type*} [Fintype E] (w : E → ℝ)
    (M : E → Matrix X X ℂ) (hM : ∀ k, (M k).PosSemidef)
    (hw : ∀ k, 0 ≤ w k) (hw1 : ∑ k, w k = 1)
    (hT : (∑ k, (w k : ℂ) • M k).PosSemidef) :
    (∑ k, w k * entropy (M k) (hM k)) ≤
      entropy (∑ k, (w k : ℂ) • M k) hT := by
  let U := star hT.1.eigenvectorUnitary
  let W₀ k := U * (hM k).1.eigenvectorUnitary
  let T := ∑ k, (w k : ℂ) • M k
  have hdiag i : hT.1.eigenvalues i =
      ∑ k, w k * ∑ j, weight (W₀ k) i j * (hM k).1.eigenvalues j := by
    calc
      _ = ((conjStarAlgAut ℂ _ U T) i i).re := by
        change _ = ((conjStarAlgAut ℂ _ (star hT.1.eigenvectorUnitary) T) i i).re
        rw [hT.1.conjStarAlgAut_star_eigenvectorUnitary]
        simp
      _ = ∑ k, w k * ((conjStarAlgAut ℂ _ U (M k)) i i).re := by
        have hsum : conjStarAlgAut ℂ _ U T =
            ∑ k, (w k : ℂ) • conjStarAlgAut ℂ _ U (M k) := by
          unfold T
          rw [map_sum]
          simp only [map_smul]
        rw [hsum]
        simp [Matrix.sum_apply, Matrix.smul_apply, Complex.mul_re]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro k _
        rw [diagonal_basis_change _ (hM k).1]
  unfold entropy
  conv_rhs => enter [2,i]; rw [hdiag]
  exact double_jensen w (fun k => weight (W₀ k)) (fun k => (hM k).1.eigenvalues)
    hw hw1 (fun k => weight_nonneg (W₀ k)) (fun k => weight_row (W₀ k))
    (fun k => weight_col (W₀ k)) (fun k => (hM k).eigenvalues_nonneg)

#print axioms weight_row
#print axioms weight_col
#print axioms diagonal_basis_change
#print axioms entropy_concave
end PlatypusV2.TriangleMatrixEntropy

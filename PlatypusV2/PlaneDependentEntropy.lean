module
public import PlatypusV2.PlaneQuantumBlock

@[expose] public section
open BigOperators Matrix
open scoped ComplexOrder
namespace PlatypusV2.PlaneDependentEntropy
open TriangleMatrixEntropy M4SpectralEntropy PlaneQuantumBlock

theorem entropy_reindex_equiv {X Y : Type*} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] (e : X ≃ Y) {M : Matrix Y Y ℂ}
    (hM : M.PosSemidef) (hN : (M.submatrix e e).PosSemidef) :
    entropy _ hN = entropy _ hM := by
  rw [entropy_roots _ hM, entropy_roots _ hN]
  have hp : (M.submatrix e e).charpoly = M.charpoly :=
    Matrix.charpoly_reindex e.symm M
  rw [hp]

theorem entropy_dependent_blocks {J : Type*} {X : J → Type*}
    [Fintype J] [DecidableEq J] [∀ j, Fintype (X j)] [∀ j, DecidableEq (X j)]
    (B : ∀ j, Matrix (X j) (X j) ℂ) (hB : ∀ j, (B j).PosSemidef)
    (hD : (Matrix.blockDiagonal' B).PosSemidef) :
    entropy _ hD = ∑ j, entropy _ (hB j) := by
  let V (j : J) := star (hB j).1.eigenvectorUnitary
  let U₀ := Matrix.blockDiagonal' (fun j => (V j : Matrix (X j) (X j) ℂ))
  have hu : U₀ ∈ unitary (Matrix (Σ j, X j) (Σ j, X j) ℂ) := by
    rw [Unitary.mem_iff]
    constructor
    · unfold U₀
      rw [Matrix.star_eq_conjTranspose,Matrix.blockDiagonal'_conjTranspose,←Matrix.blockDiagonal'_mul]
      simp_rw [←Matrix.star_eq_conjTranspose,Unitary.coe_star_mul_self]
      exact Matrix.blockDiagonal'_one
    · unfold U₀
      rw [Matrix.star_eq_conjTranspose,Matrix.blockDiagonal'_conjTranspose,←Matrix.blockDiagonal'_mul]
      have hfun : (fun i => (V i : Matrix (X i) (X i) ℂ) * (V i : Matrix (X i) (X i) ℂ)ᴴ) = 1 := by
        funext i
        exact (Unitary.mem_iff.mp (V i).property).2
      rw [hfun,Matrix.blockDiagonal'_one]
  let U : unitary (Matrix (Σ j, X j) (Σ j, X j) ℂ) := ⟨U₀,hu⟩
  have hd : Unitary.conjStarAlgAut ℂ _ U (Matrix.blockDiagonal' B) =
      diagonal (fun i : Σ j, X j => ((hB i.1).1.eigenvalues i.2 : ℂ)) := by
    rw [Unitary.conjStarAlgAut_apply]
    change U₀ * Matrix.blockDiagonal' B * star U₀ = _
    unfold U₀
    rw [Matrix.star_eq_conjTranspose,Matrix.blockDiagonal'_conjTranspose,←Matrix.blockDiagonal'_mul,
      ←Matrix.blockDiagonal'_mul]
    have hh (i : J) :
        (V i : Matrix (X i) (X i) ℂ) * B i * (V i : Matrix (X i) (X i) ℂ)ᴴ =
          diagonal (fun k => ((hB i).1.eigenvalues k : ℂ)) := by
      have h := (hB i).1.conjStarAlgAut_star_eigenvectorUnitary
      rw [Unitary.conjStarAlgAut_apply,Matrix.star_eq_conjTranspose] at h
      exact h
    simp_rw [hh]
    rw [Matrix.blockDiagonal'_diagonal]
  rw [entropy_of_diagonalization hD U _ hd,Fintype.sum_sigma]
  rfl

#print axioms entropy_reindex_equiv
#print axioms entropy_dependent_blocks
end PlatypusV2.PlaneDependentEntropy

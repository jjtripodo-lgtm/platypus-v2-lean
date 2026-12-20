module
public import PlatypusV2.M4SpectralEntropy
public import PlatypusV2.PlaneEntropyChain

@[expose] public section

open Matrix BigOperators
open scoped ComplexOrder
namespace PlatypusV2.PlaneQuantumBlock
open TriangleMatrixEntropy M4SpectralEntropy
variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

noncomputable def rootEntropy (s : Multiset ℂ) : ℝ :=
  (s.map (fun z => Real.negMulLog z.re)).sum

theorem entropy_roots (M : Matrix X X ℂ) (hM : M.PosSemidef) :
    entropy M hM = rootEntropy M.charpoly.roots := by
  rw [hM.1.roots_charpoly_eq_eigenvalues]
  simp only [entropy, rootEntropy, Finset.sum, Multiset.map_map, Function.comp_def]
  rfl

theorem entropy_direct_sum {A : Matrix X X ℂ} {B : Matrix Y Y ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hAB : (fromBlocks A 0 0 B).PosSemidef) :
    entropy _ hAB = entropy _ hA + entropy _ hB := by
  rw [entropy_roots _ hAB, entropy_roots _ hA, entropy_roots _ hB,
    Matrix.charpoly_fromBlocks_zero₁₂,
    Polynomial.roots_mul (mul_ne_zero A.charpoly_monic.ne_zero B.charpoly_monic.ne_zero)]
  simp [rootEntropy]

theorem entropy_scaled_psd {A : Matrix X X ℂ} (hA : A.PosSemidef) (p : ℝ)
    (hpA : ((p : ℂ) • A).PosSemidef) :
    entropy _ hpA = p * entropy _ hA + A.trace.re * Real.negMulLog p := by
  have h := entropy_of_diagonalization hpA (star hA.1.eigenvectorUnitary)
    (fun i => p*hA.1.eigenvalues i)
  have hu : Unitary.conjStarAlgAut ℂ _ (star hA.1.eigenvectorUnitary) ((p : ℂ) • A) =
      diagonal (fun i => ((p*hA.1.eigenvalues i : ℝ) : ℂ)) := by
    rw [map_smul, hA.1.conjStarAlgAut_star_eigenvectorUnitary]
    ext i j
    by_cases he : i = j
    · subst j
      simp [Matrix.smul_apply]
    · simp [Matrix.smul_apply, he]
  rw [h hu]
  simp only [Real.negMulLog_mul, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  have ht := congrArg Complex.re hA.1.trace_eq_sum_eigenvalues
  have htr : A.trace.re = ∑ i, hA.1.eigenvalues i := by
    simpa [map_sum Complex.reAddGroupHom] using ht
  rw [htr]
  unfold entropy
  ring

/-- Binary quantum flag entropy rule for two actual normalized positive
blocks, valid also at flag weights 0 and 1. -/
theorem entropy_binary_flag {A : Matrix X X ℂ} {B : Matrix Y Y ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hAt : A.trace = 1) (hBt : B.trace = 1)
    (p : ℝ) (hpA : ((p : ℂ) • A).PosSemidef) (hpB : (((1-p : ℝ) : ℂ) • B).PosSemidef)
    (hAB : (fromBlocks ((p : ℂ) • A) 0 0 (((1-p : ℝ) : ℂ) • B)).PosSemidef) :
    entropy _ hAB = Real.binEntropy p + p*entropy _ hA + (1-p)*entropy _ hB := by
  rw [entropy_direct_sum hpA hpB hAB, entropy_scaled_psd hA p hpA,
    entropy_scaled_psd hB (1-p) hpB, hAt,hBt,Complex.one_re,
    Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  ring

theorem charpoly_flag_blocks (B : Y → Matrix X X ℂ) :
    (Matrix.blockDiagonal B).charpoly = ∏ y, (B y).charpoly := by
  unfold Matrix.charpoly
  have h : (Matrix.blockDiagonal B).charmatrix = Matrix.blockDiagonal (fun y => (B y).charmatrix) := by
    ext u v
    rcases u with ⟨i,a⟩
    rcases v with ⟨j,b⟩
    by_cases hz : a = b
    · subst b
      by_cases hxy : i=j
      · subst j
        simp [Matrix.charmatrix,Matrix.blockDiagonal]
      · simp [Matrix.charmatrix,Matrix.blockDiagonal,hxy]
    · simp [Matrix.charmatrix,Matrix.blockDiagonal,hz]
  rw [h, Matrix.det_blockDiagonal]

theorem entropy_finite_flags (B : Y → Matrix X X ℂ) (hB : ∀ y, (B y).PosSemidef)
    (hD : (Matrix.blockDiagonal B).PosSemidef) :
    entropy _ hD = ∑ y, entropy _ (hB y) := by
  simp_rw [entropy_roots]
  rw [charpoly_flag_blocks, Polynomial.roots_prod]
  · unfold rootEntropy
    change _ = (Finset.univ.val.map (fun y => ((B y).charpoly.roots.map
      (fun z : ℂ => Real.negMulLog z.re)).sum)).sum
    generalize (Finset.univ : Finset Y).val = L
    induction L using Multiset.induction with
    | empty => simp
    | cons y L ih => simp [ih]
  · exact Finset.prod_ne_zero_iff.mpr (fun y _ => (B y).charpoly_monic.ne_zero)

theorem entropy_finite_normalized_flags (B : Y → Matrix X X ℂ)
    (hB : ∀ y, (B y).PosSemidef) (hT : ∀ y, (B y).trace = 1) (p : Y → ℝ)
    (hP : ∀ y, ((p y : ℂ) • B y).PosSemidef)
    (hD : (Matrix.blockDiagonal (fun y => (p y : ℂ) • B y)).PosSemidef) :
    entropy _ hD = PlaneEntropyChain.shannon p + ∑ y, p y * entropy _ (hB y) := by
  rw [entropy_finite_flags _ hP hD]
  have hs y := entropy_scaled_psd (hB y) (p y) (hP y)
  simp_rw [hs, hT, Complex.one_re, one_mul]
  simp only [Finset.sum_add_distrib, PlaneEntropyChain.shannon, add_comm]

#print axioms entropy_finite_normalized_flags
#print axioms entropy_direct_sum
#print axioms entropy_scaled_psd
#print axioms entropy_binary_flag
end PlatypusV2.PlaneQuantumBlock

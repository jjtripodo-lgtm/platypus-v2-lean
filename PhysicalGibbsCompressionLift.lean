module
public import PhysicalDPIInput
public import PlatypusPauliBlocks

@[expose] public section
namespace HeterogeneousPlatypus
open PlatypusSpectralEffects PlatypusFrenkelEntropy
open scoped ComplexOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

open PlatypusDiagonalFunctional
open PlatypusMatrixLogWeights PlatypusTraceExpVariational PlatypusBlockEntropy
open PlatypusGibbsDensity PlatypusSpectralComposition PlatypusPauliBlocks

theorem pureLift_entropy (W : Matrix ι ι ℂ) (hW : W.PosSemidef) :
    matEntropy (pureLift_posSemidef W hW).isHermitian = matEntropy hW.isHermitian := by
  let A : Bool → Matrix ι ι ℂ := fun b => if b then 0 else W
  have hA (b : Bool) : (A b).IsHermitian := by cases b <;> simp [A, hW.isHermitian]
  have he : pureLift W = Matrix.blockDiagonal A := by
    ext ⟨i,b⟩ ⟨j,c⟩
    cases b <;> cases c <;> simp [pureLift, A, Matrix.blockDiagonal_apply]
  have hz : ∀ h : (0 : Matrix ι ι ℂ).IsHermitian, matEntropy h = 0 := by
    intro h
    simp [matEntropy]
  have aux : ∀ h : (pureLift W).IsHermitian, matEntropy h = matEntropy hW.isHermitian := by
    rw [he]
    intro h
    change matEntropy (block_hermitian A hA) = _
    rw [block_entropy A hA, Fintype.sum_bool]
    have ht : matEntropy (hA true) = 0 := hz _
    rw [ht, zero_add]
  exact aux _

theorem pureLift_entropyDifference (W : Matrix ι ι ℂ) (hW : W.PosSemidef)
    (M : Matrix (ι × Bool) (ι × Bool) ℂ) (hM : M.PosDef) :
    entropyDifference (pureLift W) M (pureLift_posSemidef W hW).isHermitian hM.isHermitian
      = -(matEntropy hW.isHermitian +
        (W * siteBlock (spectralMatrix hM.isHermitian Real.log) false).trace.re) := by
  have hPair := congrArg Complex.re (pureLift_pair W (spectralMatrix hM.isHermitian Real.log))
  change (pureLift W * spectralMatrix hM.isHermitian Real.log).trace.re =
    (W * siteBlock (spectralMatrix hM.isHermitian Real.log) false).trace.re at hPair
  have he := pureLift_entropy W hW
  unfold entropyDifference matEntropy at *
  rw [hPair]
  linarith

noncomputable def compressedLog
    (M : Matrix (ι × Bool) (ι × Bool) ℂ) (hM : M.PosDef) : Matrix ι ι ℂ :=
  siteBlock (spectralMatrix hM.isHermitian Real.log) false

theorem compressedLog_hermitian
    (M : Matrix (ι × Bool) (ι × Bool) ℂ) (hM : M.PosDef) :
    (compressedLog M hM).IsHermitian := by
  unfold compressedLog
  change (siteBlocks (spectralMatrix hM.isHermitian Real.log) false).IsHermitian
  apply siteBlocks_hermitian
  rw [form_eq]
  exact Matrix.isHermitian_mul_mul_conjTranspose _ (rd_hermitian _)

end HeterogeneousPlatypus
#print axioms HeterogeneousPlatypus.pureLift_entropy
#print axioms HeterogeneousPlatypus.pureLift_entropyDifference
#print axioms HeterogeneousPlatypus.compressedLog_hermitian

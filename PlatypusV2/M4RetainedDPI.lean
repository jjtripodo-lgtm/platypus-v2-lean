module
public import PlatypusV2.M4PhysicalGibbs
public import PhysicalBiasedSurvival

@[expose] public section
namespace PlatypusV2.M4RetainedDPI
open Matrix PlatypusV2.M4PhysicalGibbs
open PlatypusGibbsDensity PlatypusBlockEntropy PlatypusFrenkelMidpoint
open PlatypusTraceExpVariational PlatypusFrenkelEntropy PlatypusMatrixLogWeights
open PlatypusFixedPinchDPI PlatypusUnitaryPinchDPI PlatypusPauliBlocks
open PlatypusInertiaResolvent PlatypusSurvivingPinch
open scoped ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def uniformLift (W : Matrix ι ι ℂ) : Matrix (ι × Fin 3) (ι × Fin 3) ℂ :=
  blockDiagonal (fun _ : Fin 3 => ((1/3 : ℝ) : ℂ) • W)

theorem uniformLift_pd {W : Matrix ι ι ℂ} (hW : W.PosDef) : (uniformLift W).PosDef := by
  apply block_posDef
  intro _
  apply hW.smul
  exact Complex.zero_lt_real.mpr (by norm_num : (0:ℝ) < 1/3)

omit [DecidableEq ι] in
theorem uniformLift_pair (W : Matrix ι ι ℂ) (M : Matrix (ι × Fin 3) (ι × Fin 3) ℂ) :
    (uniformLift W * M).trace = (W * flatExpect M).trace := by
  unfold Matrix.trace Matrix.diag
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, uniformLift, Matrix.blockDiagonal_apply,
    Matrix.smul_apply, smul_eq_mul, flatExpect, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro q _
  simp
  ring

theorem uniformLift_entropy {W : Matrix ι ι ℂ} (hW : W.PosDef) (ht : W.trace = 1) :
    matEntropy (uniformLift_pd hW).isHermitian = matEntropy hW.isHermitian + Real.log 3 := by
  let hR (_ : Fin 3) := smul_hermitian hW.isHermitian (1/3)
  change matEntropy (block_hermitian _ hR) = _
  rw [block_entropy _ hR]
  have hs := entropy_scale hW.isHermitian (by norm_num : (0:ℝ) < 1/3)
  rw [ht, Complex.one_re] at hs
  change matEntropy (hR 0) = _ at hs
  simp only [Fin.sum_univ_three]
  change matEntropy (hR 0) + matEntropy (hR 0) + matEntropy (hR 0) = _
  rw [hs, one_div, Real.log_inv]
  ring

theorem uniformLift_relativeEntropy
    {W : Matrix ι ι ℂ} (hW : W.PosDef) (ht : W.trace = 1)
    {A : Matrix (ι × Fin 3) (ι × Fin 3) ℂ} (hA : A.PosDef) :
    entropyDifference (uniformLift W) A (uniformLift_pd hW).isHermitian hA.isHermitian =
      -(matEntropy hW.isHermitian +
        (W * flatExpect (spectralMatrix hA.isHermitian Real.log)).trace.re) - Real.log 3 := by
  have hp := congrArg Complex.re (uniformLift_pair W (spectralMatrix hA.isHermitian Real.log))
  have he := uniformLift_entropy hW ht
  unfold entropyDifference matEntropy at *
  rw [hp]
  linarith

omit [Fintype ι] [DecidableEq ι] in
theorem uniformLift_pinch [Fintype ι] (U W : Matrix ι ι ℂ) :
    midpoint (uniformLift W)
      (blockDiagonal (fun _ : Fin 3 => U) * uniformLift W *
      (blockDiagonal (fun _ : Fin 3 => U))ᴴ) =
      uniformLift (midpoint W (U * W * Uᴴ)) := by
  unfold uniformLift
  rw [blockDiagonal_conjTranspose, ← blockDiagonal_mul, ← blockDiagonal_mul]
  ext ⟨i,a⟩ ⟨j,b⟩
  simp only [PlatypusFrenkelMidpoint.midpoint, Matrix.smul_apply, Matrix.add_apply,
    Matrix.blockDiagonal_apply, Matrix.mul_smul, Matrix.smul_mul]
  (split_ifs <;> simp); ring

theorem physicalGibbs_pinch [Nonempty ι] (U : Matrix ι ι ℂ) (hu : Uᴴ * U = 1)
    {A : Matrix (ι × Fin 3) (ι × Fin 3) ℂ} (hA : A.PosDef) :
    let V := blockDiagonal (fun _ : Fin 3 => U)
    physicalGibbs A ≤ physicalGibbs (midpoint A (V * A * Vᴴ)) := by
  dsimp only
  let V := blockDiagonal (fun _ : Fin 3 => U)
  have hv : Vᴴ * V = 1 := by
    rw [show V = _ by rfl, blockDiagonal_conjTranspose, ← blockDiagonal_mul]
    simp only [hu]
    exact blockDiagonal_one
  let HA := flatExpect (spectralMatrix hA.isHermitian Real.log)
  have hHA : HA.IsHermitian := by
    apply flatExpect_hermitian
    rw [← cfc_eq_spectralMatrix]
    exact (cfc_predicate Real.log A).isHermitian
  let W := gibbs hHA
  have hw : W.PosDef := gibbs_pd _
  have ht : W.trace = 1 := gibbs_trace _
  let W' := midpoint W (U * W * Uᴴ)
  have hw' : W'.PosDef := positive_pinch hw hu
  have ht' : W'.trace = 1 := (pinch_trace U W hu).trans ht
  have hl := uniformLift_pd hw
  have hl' := positive_pinch hl hv
  have hA' := positive_pinch hA hv
  have hd := relativeEntropy_unitary_pinch hv hl.posSemidef hA.posSemidef
    hl'.posSemidef hA'.posSemidef
    (fun i hi => False.elim ((hA.eigenvalues_pos i).ne' hi))
    (fun i hi => False.elim ((hA'.eigenvalues_pos i).ne' hi))
  let P := midpoint A (V * A * Vᴴ)
  have he : midpoint (uniformLift W) (V * uniformLift W * Vᴴ) = uniformLift W' :=
    uniformLift_pinch U W
  have hdc {X Y Z : Matrix (ι × Fin 3) (ι × Fin 3) ℂ} (hX : X.IsHermitian)
      (hY : Y.IsHermitian) (hZ : Z.IsHermitian) (h : X = Y) :
      entropyDifference X Z hX hZ = entropyDifference Y Z hY hZ := by subst Y; rfl
  change entropyDifference (midpoint (uniformLift W) (V * uniformLift W * Vᴴ)) P
    hl'.isHermitian hA'.isHermitian ≤
      entropyDifference (uniformLift W) A hl.isHermitian hA.isHermitian at hd
  rw [hdc _ (uniformLift_pd hw').isHermitian _ he,
    uniformLift_relativeEntropy hw' ht' hA', uniformLift_relativeEntropy hw ht hA] at hd
  let HP := flatExpect (spectralMatrix hA'.isHermitian Real.log)
  have hHP : HP.IsHermitian := by
    apply flatExpect_hermitian
    rw [← cfc_eq_spectralMatrix]
    exact (cfc_predicate Real.log P).isHermitian
  have h1 := gibbs_inequality hHP hw'.posSemidef ht'
  have h0 := gibbs_attain hHA
  change (W * HA).trace.re + matEntropy hw.isHermitian = _ at h0
  have hlog : Real.log (matExp hHA).trace.re ≤ Real.log (matExp hHP).trace.re := by
    change -(matEntropy hw'.isHermitian + (W' * HP).trace.re) - Real.log 3 ≤
      -(matEntropy hw.isHermitian + (W * HA).trace.re) - Real.log 3 at hd
    linarith
  rw [physicalGibbs_eq_matrix_formula hA, physicalGibbs_eq_matrix_formula hA']
  exact (Real.log_le_log_iff (z_positive _) (z_positive _)).mp hlog

#print axioms uniformLift_relativeEntropy
#print axioms physicalGibbs_pinch
end PlatypusV2.M4RetainedDPI

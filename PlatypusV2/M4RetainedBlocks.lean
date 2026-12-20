module
public import PlatypusV2.M4RetainedDPI
public import PlatypusV2.M4BornAlignment

@[expose] public section

namespace PlatypusV2.M4RetainedBlocks
open Matrix PlatypusV2.M4PhysicalGibbs PlatypusV2.M4RetainedDPI
open PlatypusTraceExpVariational PlatypusBlockEntropy PlatypusBlockLogShift
open PlatypusMatrixLogWeights PlatypusSurvivingBlocks PlatypusInertiaResolvent
open scoped ComplexOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def swapRetained : ((ι × Bool) × Fin 3) ≃ ((ι × Fin 3) × Bool) where
  toFun p := ((p.1.1,p.2),p.1.2)
  invFun p := ((p.1.1,p.2),p.1.2)
  left_inv := by rintro ⟨⟨i,b⟩,c⟩; rfl
  right_inv := by rintro ⟨⟨i,b⟩,c⟩; rfl

omit [Fintype ι] [DecidableEq ι] in
theorem flatExpect_balanced_reindex (L : Bool → Matrix (ι × Fin 3) (ι × Fin 3) ℂ) :
    flatExpect ((blockDiagonal L).submatrix swapRetained swapRetained) =
      blockDiagonal (fun b => flatExpect (L b)) := by
  ext ⟨i,b⟩ ⟨j,c⟩
  by_cases h : b = c
  · subst c
    simp [flatExpect,Matrix.blockDiagonal_apply,swapRetained]
  · simp [flatExpect,Matrix.blockDiagonal_apply,swapRetained,h]

omit [Fintype ι] [DecidableEq ι] in
theorem flatExpect_logshift (B : Matrix (ι × Fin 3) (ι × Fin 3) ℂ) (s : ℝ)
    [DecidableEq ι] :
    flatExpect (B - (s : ℂ) • 1) = flatExpect B - (s : ℂ) • 1 := by
  ext i j
  by_cases h : i = j
  · subst j
    simp [flatExpect, Fin.sum_univ_three]
    ring
  · simp [flatExpect, h, Prod.ext_iff]

theorem physicalGibbs_balanced_blocks (B : Bool → Matrix (ι × Fin 3) (ι × Fin 3) ℂ)
    (hB : ∀ b, (B b).PosDef) :
    physicalGibbs ((blockDiagonal (fun b => ((1/2 : ℝ) : ℂ) • B b)).submatrix
      swapRetained swapRetained) = (physicalGibbs (B false) + physicalGibbs (B true))/2 := by
  let D := blockDiagonal (fun b => ((1/2 : ℝ) : ℂ) • B b)
  have hD : D.PosDef := by
    apply PlatypusSurvivingPinch.block_posDef
    intro b
    exact (hB b).smul (Complex.zero_lt_real.mpr (by norm_num))
  let A := D.submatrix swapRetained swapRetained
  have hA : A.PosDef := hD.submatrix swapRetained.injective
  let L := fun b => spectralMatrix (hB b).isHermitian Real.log
  let H := fun b => flatExpect (L b)
  have hH (b : Bool) : (H b).IsHermitian := by
    apply flatExpect_hermitian
    dsimp [L]
    rw [← cfc_eq_spectralMatrix]
    exact (cfc_predicate Real.log (B b)).isHermitian
  let K := fun b => H b - (Real.log 2 : ℂ) • 1
  have hK b : (K b).IsHermitian :=
    (hH b).sub (smul_hermitian Matrix.isHermitian_one (Real.log 2))
  have hLog : flatExpect (spectralMatrix hA.isHermitian Real.log) = blockDiagonal K := by
    rw [spectral_reindex hD.isHermitian swapRetained hA.isHermitian]
    dsimp [D] at hD ⊢
    rw [log_balanced_blocks B hB, flatExpect_balanced_reindex]
    congr 1
    funext b
    exact flatExpect_logshift (L b) (Real.log 2)
  change physicalGibbs A = _
  rw [physicalGibbs_eq_matrix_formula hA, PlatypusOneSiteBudget.traceExp_congr _ (block_hermitian _ hK) hLog,
    block_trace_exp K hK, Fintype.sum_bool,
    physicalGibbs_eq_matrix_formula (hB false), physicalGibbs_eq_matrix_formula (hB true)]
  simp only [expShift_balanced (hH _) (hK _), Matrix.trace_smul, smul_eq_mul, Complex.add_re]
  simp [Complex.mul_re]
  ring

open PlatypusFrenkelMidpoint

noncomputable def signOnOutcome : Matrix (ι × Bool) (ι × Bool) ℂ :=
  diagonal (fun i => if i.2 then -1 else 1)

theorem signOnOutcome_unitary : (signOnOutcome (ι := ι))ᴴ * signOnOutcome = 1 := by
  unfold signOnOutcome
  rw [diagonal_conjTranspose, diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst j
    rcases i with ⟨i,b⟩
    cases b <;> simp
  · simp [hij]

noncomputable def coordinateBranch (A : Matrix ((ι × Bool) × Fin 3) ((ι × Bool) × Fin 3) ℂ)
    (b : Bool) : Matrix (ι × Fin 3) (ι × Fin 3) ℂ :=
  A.submatrix (fun i => ((i.1,b),i.2)) (fun i => ((i.1,b),i.2))

theorem coordinate_pinch_blocks (A : Matrix ((ι × Bool) × Fin 3) ((ι × Bool) × Fin 3) ℂ) :
    let V := blockDiagonal (fun _ : Fin 3 => signOnOutcome (ι := ι))
    midpoint A (V * A * Vᴴ) =
      (blockDiagonal (fun b => coordinateBranch A b)).submatrix swapRetained swapRetained := by
  dsimp only
  have hD : blockDiagonal (fun _ : Fin 3 => signOnOutcome (ι := ι)) =
      diagonal (fun i : ((ι × Bool) × Fin 3) => if i.1.2 then (-1:ℂ) else 1) := by
    ext ⟨⟨i,b⟩,q⟩ ⟨⟨j,c⟩,r⟩
    simp [signOnOutcome, Matrix.blockDiagonal_apply, Matrix.diagonal_apply, Prod.ext_iff]
    split_ifs <;> simp_all
  rw [hD, diagonal_conjTranspose]
  ext ⟨⟨i,b⟩,q⟩ ⟨⟨j,c⟩,r⟩
  cases b <;> cases c <;>
    simp [diagonal_mul, mul_diagonal, PlatypusFrenkelMidpoint.midpoint, coordinateBranch, swapRetained, Matrix.blockDiagonal_apply] <;> ring

theorem physicalGibbs_balanced_basis_DPI [Nonempty ι]
    {A : Matrix ((ι × Bool) × Fin 3) ((ι × Bool) × Fin 3) ℂ} (hA : A.PosDef) :
    physicalGibbs A ≤ (physicalGibbs ((2:ℂ) • coordinateBranch A false) +
      physicalGibbs ((2:ℂ) • coordinateBranch A true))/2 := by
  have hd := physicalGibbs_pinch (signOnOutcome (ι := ι)) signOnOutcome_unitary hA
  dsimp only at hd
  rw [coordinate_pinch_blocks] at hd
  have hB (b : Bool) : ((2:ℂ) • coordinateBranch A b).PosDef := by
    apply PosDef.smul
    · apply hA.submatrix
      intro i j he
      exact Prod.ext (congrArg (fun a => a.1.1) he) (congrArg (fun (a : (ι × Bool) × Fin 3) => a.2) he)
    · exact Complex.zero_lt_real.mpr (by norm_num : (0:ℝ) < 2)
  have hb := physicalGibbs_balanced_blocks _ hB
  have hh (b : Bool) : ((1/2:ℝ):ℂ) • (2:ℂ) • coordinateBranch A b =
      coordinateBranch A b := by rw [smul_smul]; norm_num
  simp only [hh] at hb
  exact hd.trans_eq hb

#print axioms physicalGibbs_balanced_basis_DPI
#print axioms physicalGibbs_balanced_blocks
end PlatypusV2.M4RetainedBlocks

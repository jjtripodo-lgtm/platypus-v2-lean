module
public import PlatypusV2.M4ProjectorBasis
public import PlatypusV2.M4RetainedBlocks
public import PlatypusV2.M4RetainedCovariance
public import PlatypusV2.M4EntropyStep

@[expose] public section

namespace PlatypusV2.M4PhysicalSurvival
open Matrix PlatypusV2.M4PhysicalGibbs PlatypusV2.M4PhysicalConditionals
open PlatypusV2.M4ProjectorBasis PlatypusV2.M4RetainedBlocks PlatypusV2.M4RetainedCovariance
open PlatypusOneSiteBudget
open scoped ComplexOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
abbrev Raw (ι : Type*) := Matrix ((ι × Fin 3) × Fin 2) ((ι × Fin 3) × Fin 2) ℂ

def swapAxis : ((ι × Fin 2) × Fin 3) ≃ ((ι × Fin 3) × Fin 2) where
  toFun p := ((p.1.1,p.2),p.1.2)
  invFun p := ((p.1.1,p.2),p.1.2)
  left_inv := by rintro ⟨⟨i,b⟩,q⟩; rfl
  right_inv := by rintro ⟨⟨i,b⟩,q⟩; rfl

def axisLabels (b c : Fin 2) (h : b ≠ c) : Bool ≃ Fin 2 where
  toFun x := if x then c else b
  invFun x := if x = b then false else true
  left_inv := by intro x; cases x <;> simp [Ne.symm h]
  right_inv := by
    intro x
    fin_cases b <;> fin_cases c <;> fin_cases x <;> simp_all

noncomputable def rotated (ρ : Raw ι) (U : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix ((ι × Fin 2) × Fin 3) ((ι × Fin 2) × Fin 3) ℂ :=
  let R := (blockDiagonal (fun _ : ι => Uᴴ)).submatrix
    (Equiv.prodComm ι (Fin 2)) (Equiv.prodComm ι (Fin 2))
  let V := blockDiagonal (fun _ : Fin 3 => R)
  V * ρ.submatrix swapAxis swapAxis * Vᴴ

noncomputable def rotateUnitary (U : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (ι × Fin 2) (ι × Fin 2) ℂ :=
  (blockDiagonal (fun _ : ι => Uᴴ)).submatrix
    (Equiv.prodComm ι (Fin 2)) (Equiv.prodComm ι (Fin 2))

omit [Nonempty ι] in
theorem rotateUnitary_unitary {U : Matrix (Fin 2) (Fin 2) ℂ} (hU : Uᴴ * U = 1) :
    (rotateUnitary (ι := ι) U)ᴴ * rotateUnitary U = 1 := by
  unfold rotateUnitary
  rw [show ((blockDiagonal (fun _ : ι => Uᴴ)).submatrix
      (Equiv.prodComm ι (Fin 2)) (Equiv.prodComm ι (Fin 2)))ᴴ =
      (blockDiagonal (fun _ : ι => Uᴴ))ᴴ.submatrix
        (Equiv.prodComm ι (Fin 2)) (Equiv.prodComm ι (Fin 2)) by rfl,
    submatrix_mul_equiv, blockDiagonal_conjTranspose, ← blockDiagonal_mul]
  simp only [conjTranspose_conjTranspose, mul_eq_one_comm.mp hU]
  change (blockDiagonal (1 : ι → Matrix (Fin 2) (Fin 2) ℂ)).submatrix _ _ = _
  rw [blockDiagonal_one, submatrix_one_equiv]

omit [Nonempty ι] in
theorem rotated_pd {ρ : Raw ι} (hρ : ρ.PosDef) {U : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : Uᴴ * U = 1) : (rotated ρ U).PosDef := by
  let V := blockDiagonal (fun _ : Fin 3 => rotateUnitary (ι := ι) U)
  have hv : Vᴴ * V = 1 := by
    dsimp [V]
    rw [blockDiagonal_conjTranspose, ← blockDiagonal_mul]
    simp only [rotateUnitary_unitary hU]
    exact blockDiagonal_one
  exact conjugate_pd (U := V) (hρ.submatrix swapAxis.injective) hv (mul_eq_one_comm.mp hv)

omit [Nonempty ι] in
theorem rotated_coordinateBranch (ρ : Raw ι) (U : Matrix (Fin 2) (Fin 2) ℂ)
    (b c : Fin 2) (hbc : b ≠ c) (t : Bool) :
    let e := ((Equiv.refl ι).prodCongr (axisLabels b c hbc)).prodCongr (Equiv.refl (Fin 3))
    coordinateBranch ((rotated ρ U).submatrix e e) t =
      (basisEmbed U (axisLabels b c hbc t))ᴴ * ρ * basisEmbed U (axisLabels b c hbc t) := by
  ext ⟨i,q⟩ ⟨j,r⟩
  simp [coordinateBranch,rotated,basisEmbed, Matrix.mul_apply,Fintype.sum_prod_type,
    Matrix.blockDiagonal_apply,swapAxis,Matrix.conjTranspose_apply]
  let k := axisLabels b c hbc t
  have hs (a f : Fin 2) : (∑ x : ι, ∑ y : Fin 3,
      (starRingEnd ℂ) (if x = i ∧ y = q then U a k else 0) *
        ρ ((x,y),a) ((j,r),f)) =
      (starRingEnd ℂ) (U a k) * ρ ((i,q),a) ((j,r),f) := by
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single q]
      · simp
      · intro z _ hz
        simp [hz]
      · simp
    · intro x _ hx
      simp [hx]
    · simp
  simp only [Finset.sum_add_distrib, hs, k]

theorem normalizedConditional_eq_conditional {κ : Type*} [Fintype κ] [DecidableEq κ] [Nonempty κ]
    {ρ : Matrix (κ × Fin 2) (κ × Fin 2) ℂ} (hρ : ρ.PosDef)
    (v : Bloch) (hv : ‖v‖ = 1) (hp : (ρ * liftProjector v).trace.re = 1/2) :
    normalizedConditional ρ v = conditional ρ v := by
  have hx : (conditional ρ v).trace = 1 := by
    apply Complex.ext
    · rw [conditional_trace_born v hv, Complex.mul_re]
      norm_num [hp]
    · simpa using (Complex.nonneg_iff.mp (conditional_posDef hρ v).posSemidef.trace_nonneg).2.symm
  simp [normalizedConditional,hx]

theorem physical_conditionals_retained_DPI {ρ : Raw ι} (hρ : ρ.PosDef)
    (v : Bloch) (hv : ‖v‖ = 1)
    (hp : (ρ * liftProjector v).trace.re = 1/2)
    (hm : (ρ * liftProjector (-v)).trace.re = 1/2) :
    physicalGibbs (ρ.submatrix swapAxis swapAxis) ≤
      (physicalGibbs (normalizedConditional ρ v) +
        physicalGibbs (normalizedConditional ρ (-v)))/2 := by
  obtain ⟨U,b,c,hbc,hU,hP,hM⟩ := projector_unitary_columns v hv
  let e := (Equiv.refl ι).prodCongr (axisLabels b c hbc)
  let E := e.prodCongr (Equiv.refl (Fin 3))
  have hB := rotated_pd hρ hU
  have hd := physicalGibbs_balanced_basis_DPI (hB.submatrix E.injective)
  rw [physicalGibbs_ref_reindex e hB] at hd
  have hi := physicalGibbs_ref_unitary (rotateUnitary (ι := ι) U)
    (rotateUnitary_unitary hU) (hρ.submatrix swapAxis.injective)
  change physicalGibbs (rotated ρ U) = _ at hi
  rw [hi] at hd
  have hf := rotated_coordinateBranch ρ U b c hbc false
  have hg := rotated_coordinateBranch ρ U b c hbc true
  change coordinateBranch ((rotated ρ U).submatrix E E) false =
      (basisEmbed U b)ᴴ * ρ * basisEmbed U b at hf
  change coordinateBranch ((rotated ρ U).submatrix E E) true =
      (basisEmbed U c)ᴴ * ρ * basisEmbed U c at hg
  erw [hf,hg] at hd
  rw [← conditional_eq_basis_compression ρ v hU b hP,
      ← conditional_eq_basis_compression ρ (-v) hU c hM] at hd
  rw [normalizedConditional_eq_conditional hρ v hv hp,
      normalizedConditional_eq_conditional hρ (-v) (by simpa using hv) hm]
  exact hd

open PlatypusTraceExpVariational

theorem retained_qutrit_entropy_step_actual_survival
    {ρ : Matrix ((ι × Fin 3) × Fin 2) ((ι × Fin 3) × Fin 2) ℂ}
    (hρ : ρ.PosDef) (ht : ρ.trace = 1) {d : ℝ}
    {fQ : ℝ → ℝ} (hf : Monotone fQ)
    (remaining : ℝ) (branchRemaining : Bloch → ℝ)
    (budget : ∀ v : Bloch, ‖v‖ = 1 → inner ℝ (marginalBloch ρ) v = 0 →
      d ≤ matEntropy hρ.isHermitian -
        (matEntropy (normalizedConditional_posDef hρ v).isHermitian +
         matEntropy (normalizedConditional_posDef hρ (-v)).isHermitian)/2)
    (surviveRest : ∀ v : Bloch, ‖v‖ = 1 → inner ℝ (marginalBloch ρ) v = 0 →
      remaining ≤ (branchRemaining v + branchRemaining (-v))/2)
    (induction : ∀ v : Bloch, ‖v‖ = 1 → inner ℝ (marginalBloch ρ) v = 0 →
      fQ (physicalGibbs (normalizedConditional ρ v)) + branchRemaining v ≤
        matEntropy (normalizedConditional_posDef hρ v).isHermitian) :
    d + fQ (physicalGibbs (ρ.submatrix swapAxis swapAxis)) + remaining ≤ matEntropy hρ.isHermitian := by
  apply PlatypusV2.M4EntropyStep.retained_qutrit_conditional_entropy_step hρ ht
    (physicalGibbs (ρ.submatrix swapAxis swapAxis)) hf remaining branchRemaining budget ?_ surviveRest induction
  intro v hv hu
  have hp : (ρ * liftProjector v).trace.re = 1/2 := by
    have h := born_bloch_linear ρ v
    rw [ht,Complex.one_re,hu,add_zero] at h
    linarith
  have hm : (ρ * liftProjector (-v)).trace.re = 1/2 := by
    have h := born_bloch_linear ρ (-v)
    rw [ht,Complex.one_re,inner_neg_right,hu,neg_zero,add_zero] at h
    linarith
  exact physical_conditionals_retained_DPI hρ v hv hp hm

#print axioms retained_qutrit_entropy_step_actual_survival

#print axioms physical_conditionals_retained_DPI
end PlatypusV2.M4PhysicalSurvival

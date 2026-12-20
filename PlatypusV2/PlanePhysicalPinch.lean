module
public import PlatypusV2.PlanePhysicalReceiver
public import PlatypusV2.M4SpectralEntropy

@[expose] public section

open BigOperators Matrix
open scoped Matrix ComplexOrder
namespace PlatypusV2.PlanePhysicalPinch
open PlanePhysicalFlags PlanePhysicalReceiver M4SpectralEntropy TriangleMatrixEntropy
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {P Q : I → Type*} [∀ i, Fintype (P i)] [∀ i, Fintype (Q i)]
variable [∀ i, DecidableEq (P i)] [∀ i, DecidableEq (Q i)]

def mask (y : I → Bool) : Matrix (Inputs P) (Inputs P) ℂ :=
  diagonal fun a => if activity a = y then 1 else 0

omit [DecidableEq I] [(i : I) → Fintype (P i)] in
theorem mask_self_adjoint (y : I → Bool) : (mask (P := P) y)ᴴ = mask y := by
  ext a b
  by_cases h : a=b
  · subst b
    by_cases hy : activity a = y <;> simp [mask,Matrix.conjTranspose_apply,hy]
  · simp [mask,Matrix.conjTranspose_apply,h,Ne.symm h]

theorem activityPinch_eq_sum (ρ : Matrix (Inputs P) (Inputs P) ℂ) :
    activityPinch ρ = ∑ y : I → Bool, mask y * ρ * (mask y)ᴴ := by
  classical
  ext a a'
  simp_rw [mask_self_adjoint]
  simp [mask, activityPinch, Matrix.sum_apply, Matrix.diagonal_mul,
    Matrix.mul_diagonal,ite_mul,mul_ite]

theorem activityPinch_psd {ρ : Matrix (Inputs P) (Inputs P) ℂ}
    (hρ : ρ.PosSemidef) : (activityPinch ρ).PosSemidef := by
  rw [activityPinch_eq_sum]
  exact Matrix.posSemidef_sum _ (fun y _ => hρ.mul_mul_conjTranspose_same (mask y))

omit [(i : I) → DecidableEq (P i)] in
theorem activityPinch_trace (ρ : Matrix (Inputs P) (Inputs P) ℂ) :
    (activityPinch ρ).trace = ρ.trace := by
  unfold Matrix.trace
  simp [Matrix.diag,activityPinch]

theorem tensorRecv_psd (r : ∀ i, Env (P i) (Q i) → ℂ) {ρ : Matrix (Inputs P) (Inputs P) ℂ}
    (hρ : ρ.PosSemidef) : Matrix.PosSemidef (tensorRecv r ρ : Matrix (Recvs P Q) (Recvs P Q) ℂ) := by
  let M := tensorV r * ρ * (tensorV r)ᴴ
  have he : tensorRecv r ρ = ∑ e : Envs P Q, M.submatrix (·,e) (·,e) := by
    ext i j
    simp only [tensorRecv, Matrix.sum_apply, Matrix.submatrix_apply,M]
  rw [he]
  exact Matrix.posSemidef_sum _ (fun e _ => (hρ.mul_mul_conjTranspose_same (tensorV r)).submatrix (·,e))

theorem tensorEnv_psd (r : ∀ i, Env (P i) (Q i) → ℂ) {ρ : Matrix (Inputs P) (Inputs P) ℂ}
    (hρ : ρ.PosSemidef) : Matrix.PosSemidef (tensorEnv r ρ : Matrix (Envs P Q) (Envs P Q) ℂ) := by
  let M := tensorV r * ρ * (tensorV r)ᴴ
  have he : tensorEnv r ρ = ∑ b : Recvs P Q, M.submatrix (b,·) (b,·) := by
    ext i j
    simp only [tensorEnv_is_partial_trace, Matrix.sum_apply, Matrix.submatrix_apply,M]
  rw [he]
  exact Matrix.posSemidef_sum _ (fun b _ => (hρ.mul_mul_conjTranspose_same (tensorV r)).submatrix (b,·))

noncomputable def coherent (r : ∀ i, Env (P i) (Q i) → ℂ)
    (ρ : Matrix (Inputs P) (Inputs P) ℂ) (hρ : ρ.PosSemidef) : ℝ :=
  entropy (tensorRecv r ρ) (tensorRecv_psd r hρ) - entropy (tensorEnv r ρ) (tensorEnv_psd r hρ)

theorem generalized_plane_pinch_monotone (r : ∀ i, Env (P i) (Q i) → ℂ)
    (ρ : Matrix (Inputs P) (Inputs P) ℂ) (hρ : ρ.PosSemidef) :
    coherent r ρ hρ ≤ coherent r (activityPinch ρ) (activityPinch_psd hρ) := by
  have henv : tensorEnv r (activityPinch ρ) = tensorEnv r ρ :=
    funext (fun i => funext (fun j => tensorEnv_activity_pinch r ρ i j))
  have henvEntropy : entropy _ (tensorEnv_psd r (activityPinch_psd hρ)) =
      entropy _ (tensorEnv_psd r hρ) := by
    have aux (A B : Matrix (Envs P Q) (Envs P Q) ℂ) (hA : A.PosSemidef)
        (hB : B.PosSemidef) (h : A=B) : entropy A hA = entropy B hB := by
      subst B
      rfl
    exact aux _ _ _ _ henv
  let d b := (tensorRecv r ρ b b).re
  have hdiag : tensorRecv r (activityPinch ρ) = diagonal (fun b => (d b : ℂ)) := by
    ext b c
    by_cases h : b = c
    · subst c
      rw [Matrix.diagonal_apply_eq,tensorRecv_pinch_diagonal_preserved]
      have hp := (tensorRecv_psd r hρ).diag_nonneg (i := b)
      exact Complex.ext rfl (Complex.nonneg_iff.mp hp).2.symm
    · simp [h,tensorRecv_pinch_exact]
  have he : entropy _ (tensorRecv_psd r (activityPinch_psd hρ)) =
      ∑ b, Real.negMulLog (d b) := by
    have hD : (diagonal (fun b => (d b : ℂ))).PosSemidef := by
      rw [←hdiag]
      exact tensorRecv_psd r (activityPinch_psd hρ)
    have aux (A B : Matrix (Recvs P Q) (Recvs P Q) ℂ) (hA : A.PosSemidef)
        (hB : B.PosSemidef) (h : A=B) : entropy A hA = entropy B hB := by
      subst B
      rfl
    exact (aux _ _ _ hD hdiag).trans (entropy_diagonal d hD)
  have hr := entropy_le_diagonal _ (tensorRecv_psd r hρ)
  unfold coherent
  rw [he,henvEntropy]
  exact sub_le_sub_right hr _

#print axioms activityPinch_psd
#print axioms activityPinch_trace
#print axioms tensorRecv_psd
#print axioms tensorEnv_psd
#print axioms generalized_plane_pinch_monotone
end PlatypusV2.PlanePhysicalPinch

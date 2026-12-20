module
public import PlatypusV2.M4PhysicalGibbs
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic.FinCases

@[expose] public section
namespace PlatypusV2.M4PhysicalConditionals
open Matrix PlatypusV2.M4PhysicalGibbs
open scoped ComplexOrder Matrix.Norms.L2Operator

abbrev Bloch := EuclideanSpace ℝ (Fin 3)

noncomputable def projector (v : Bloch) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(1 + (v 2 : ℂ))/2, ((v 0 : ℂ) - Complex.I*(v 1 : ℂ))/2;
     ((v 0 : ℂ) + Complex.I*(v 1 : ℂ))/2, (1 - (v 2 : ℂ))/2]

theorem projector_trace (v : Bloch) : (projector v).trace = 1 := by
  simp [projector, Matrix.trace, Fin.sum_univ_two]
  ring

theorem projector_hermitian (v : Bloch) : (projector v).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [projector, Matrix.conjTranspose_apply]; ring

theorem projector_sq (v : Bloch) (hv : ‖v‖ = 1) : projector v * projector v = projector v := by
  have hsq := EuclideanSpace.real_norm_sq_eq v
  rw [hv, Fin.sum_univ_three] at hsq
  have hsc : (v 0 : ℂ)^2 + (v 1 : ℂ)^2 + (v 2 : ℂ)^2 = 1 := by
    exact_mod_cast hsq.symm.trans (by norm_num : (1:ℝ)^2 = 1)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [projector, Matrix.mul_apply, Fin.sum_univ_two] <;>
    ring_nf <;> linear_combination hsc / 4 - (v 1 : ℂ)^2 * Complex.I_sq / 4

theorem projector_antipodal (v : Bloch) : projector (-v) = 1 - projector v := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [projector] <;> ring

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

noncomputable def embedColumn (v : Bloch) (b : Fin 2) : Matrix (κ × Fin 2) κ ℂ :=
  fun i j => if i.1 = j then projector v i.2 b else 0

omit [Fintype κ] in
theorem continuous_embedColumn (b : Fin 2) : Continuous (embedColumn (κ := κ) · b) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  by_cases h : i.1 = j
  · simp only [embedColumn,h,ite_true]
    rcases i with ⟨i,a⟩
    fin_cases a <;> fin_cases b <;>
      simp [projector] <;> fun_prop
  · simp [embedColumn,h,continuous_const]

theorem column_mulVec_injective {v : Bloch} {a b : Fin 2}
    (hab : projector v a b ≠ 0) : Function.Injective (embedColumn (κ := κ) v b).mulVec := by
  intro x y he
  funext i
  have hi := congrFun he (i,a)
  simpa [Matrix.mulVec, dotProduct, embedColumn, ite_mul, hab] using hi

noncomputable def conditional (ρ : Matrix (κ × Fin 2) (κ × Fin 2) ℂ) (v : Bloch) :
    Matrix κ κ ℂ :=
  let U := embedColumn (κ := κ) v
  let B := (U 0)ᴴ * ρ * U 0 + (U 1)ᴴ * ρ * U 1
  B+B

theorem continuous_conditional (ρ : Matrix (κ × Fin 2) (κ × Fin 2) ℂ) :
    Continuous (conditional ρ) := by
  have hc (b : Fin 2) := continuous_embedColumn (κ := κ) b
  unfold conditional
  dsimp only
  fun_prop

theorem conditional_posDef {ρ : Matrix (κ × Fin 2) (κ × Fin 2) ℂ}
    (hρ : ρ.PosDef) (v : Bloch) : (conditional ρ v).PosDef := by
  have hn : ∃ a b, projector v a b ≠ 0 := by
    by_contra! hn
    have hz : projector v = 0 := by ext a b; exact hn a b
    simpa [hz] using projector_trace v
  obtain ⟨a,b,hab⟩ := hn
  have hp := hρ.conjTranspose_mul_mul_same (column_mulVec_injective (κ := κ) hab)
  have hs (j : Fin 2) := hρ.posSemidef.conjTranspose_mul_mul_same (embedColumn (κ := κ) v j)
  have hsum : ((embedColumn v 0)ᴴ * ρ * embedColumn v 0 +
      (embedColumn v 1)ᴴ * ρ * embedColumn v 1).PosDef := by
    fin_cases b
    · exact hp.add_posSemidef (hs 1)
    · rw [add_comm]
      exact hp.add_posSemidef (hs 0)
  exact hsum.add hsum

theorem equalize_actual_conditionals
    (r : Bloch) {ρ : Matrix (((κ × Fin 3) × Fin 2)) (((κ × Fin 3) × Fin 2)) ℂ}
    (hρ : ρ.PosDef) :
    ∃ v : Bloch, ‖v‖ = 1 ∧ inner ℝ r v = 0 ∧
      physicalGibbs (conditional ρ v) = physicalGibbs (conditional ρ (-v)) :=
  equalize_physicalGibbs r (conditional ρ) (continuous_conditional ρ).continuousOn
    (fun v _ _ => conditional_posDef hρ v)

noncomputable def normalizedConditional (ρ : Matrix (κ × Fin 2) (κ × Fin 2) ℂ)
    (v : Bloch) : Matrix κ κ ℂ :=
  (conditional ρ v).trace⁻¹ • conditional ρ v

theorem normalizedConditional_posDef [Nonempty κ] {ρ : Matrix (κ × Fin 2) (κ × Fin 2) ℂ}
    (hρ : ρ.PosDef) (v : Bloch) : (normalizedConditional ρ v).PosDef := by
  have hp := conditional_posDef hρ v
  exact hp.smul (inv_pos.mpr hp.trace_pos)

theorem normalizedConditional_trace [Nonempty κ] {ρ : Matrix (κ × Fin 2) (κ × Fin 2) ℂ}
    (hρ : ρ.PosDef) (v : Bloch) : (normalizedConditional ρ v).trace = 1 := by
  simp [normalizedConditional, Matrix.trace_smul, inv_mul_cancel₀
    (ne_of_gt (conditional_posDef hρ v).trace_pos)]

theorem continuous_normalizedConditional [Nonempty κ]
    {ρ : Matrix (κ × Fin 2) (κ × Fin 2) ℂ} (hρ : ρ.PosDef) :
    Continuous (normalizedConditional ρ) := by
  have hT : Continuous (fun v => (conditional ρ v).trace) := by
    have ht : Continuous (Matrix.trace : Matrix κ κ ℂ → ℂ) := by
      unfold Matrix.trace
      fun_prop
    exact ht.comp (continuous_conditional ρ)
  exact (hT.inv₀ (fun v => ne_of_gt (conditional_posDef hρ v).trace_pos)).smul
    (continuous_conditional ρ)

theorem equalize_normalized_conditionals [Nonempty κ]
    (r : Bloch) {ρ : Matrix (((κ × Fin 3) × Fin 2)) (((κ × Fin 3) × Fin 2)) ℂ}
    (hρ : ρ.PosDef) :
    ∃ v : Bloch, ‖v‖ = 1 ∧ inner ℝ r v = 0 ∧
      physicalGibbs (normalizedConditional ρ v) = physicalGibbs (normalizedConditional ρ (-v)) :=
  equalize_physicalGibbs r (normalizedConditional ρ)
    (continuous_normalizedConditional hρ).continuousOn
    (fun v _ _ => normalizedConditional_posDef hρ v)

#print axioms equalize_normalized_conditionals

#print axioms projector_sq
#print axioms conditional_posDef
#print axioms equalize_actual_conditionals
end PlatypusV2.M4PhysicalConditionals

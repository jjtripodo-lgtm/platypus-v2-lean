module
public import PlatypusV2.M4PhysicalConditionals

@[expose] public section
namespace PlatypusV2.M4PhysicalConditionals
open Matrix
open scoped ComplexOrder Matrix.Norms.L2Operator
variable {κ : Type*} [Fintype κ] [DecidableEq κ]
noncomputable def liftProjector (v : Bloch) : Matrix (κ × Fin 2) (κ × Fin 2) ℂ :=
  fun i j => if i.1 = j.1 then projector v i.2 j.2 else 0

theorem sum_column_products (v : Bloch) (hv : ‖v‖=1) :
    embedColumn (κ := κ) v 0 * (embedColumn v 0)ᴴ +
    embedColumn (κ := κ) v 1 * (embedColumn v 1)ᴴ = liftProjector v := by
  have hH := projector_hermitian v
  ext i j
  have hel (a b : Fin 2) : star (projector v a b) = projector v b a :=
    congrFun (congrFun hH b) a
  have hb (b : Fin 2) : (embedColumn (κ := κ) v b * (embedColumn (κ := κ) v b)ᴴ : Matrix (κ × Fin 2) (κ × Fin 2) ℂ) i j =
      if i.1 = j.1 then projector v i.2 b * projector v b j.2 else 0 := by
    rw [Matrix.mul_apply]
    rw [Finset.sum_eq_single i.1]
    · by_cases h : i.1 = j.1
      · simp [embedColumn,Matrix.conjTranspose_apply,h,hel]
      · simp [embedColumn,Matrix.conjTranspose_apply,h,Ne.symm h]
    · intro k _ hk
      simp [embedColumn,Ne.symm hk]
    · simp
  simp only [Matrix.add_apply,hb,liftProjector]
  split_ifs
  · have hs := congrFun (congrFun (projector_sq v hv) i.2) j.2
    simpa only [Matrix.mul_apply, Fin.sum_univ_two] using hs
  · exact add_zero _

theorem conditional_trace_born (v : Bloch) (hv : ‖v‖=1)
    (ρ : Matrix (κ × Fin 2) (κ × Fin 2) ℂ) :
    (conditional ρ v).trace = 2 * (ρ * liftProjector v).trace := by
  unfold conditional
  dsimp only
  simp only [Matrix.trace_add]
  have hc (b : Fin 2) : ((embedColumn v b)ᴴ * ρ * embedColumn v b).trace =
      (ρ * (embedColumn v b * (embedColumn v b)ᴴ)).trace := by
    rw [Matrix.trace_mul_comm ((embedColumn v b)ᴴ * ρ) (embedColumn v b),
      ← Matrix.mul_assoc, Matrix.trace_mul_comm]
  rw [hc 0, hc 1]
  have hp := sum_column_products (κ := κ) v hv
  rw [← hp, Matrix.mul_add, Matrix.trace_add]
  ring
noncomputable def pauli (i : Fin 3) : Matrix (Fin 2) (Fin 2) ℂ :=
  ![!![0,1;1,0], !![0,-Complex.I;Complex.I,0], !![1,0;0,-1]] i

noncomputable def liftPauli (a : Fin 3) : Matrix (κ × Fin 2) (κ × Fin 2) ℂ :=
  fun i j => if i.1 = j.1 then pauli a i.2 j.2 else 0

noncomputable def marginalBloch (ρ : Matrix (κ × Fin 2) (κ × Fin 2) ℂ) : Bloch :=
  WithLp.toLp 2 (fun i => (ρ * liftPauli i).trace.re)

omit [Fintype κ] in
theorem liftProjector_expansion (v : Bloch) :
    (2 : ℂ) • liftProjector (κ := κ) v =
      1 + ((v 0 : ℂ) • liftPauli 0 + (v 1 : ℂ) • liftPauli 1 + (v 2 : ℂ) • liftPauli 2) := by
  ext ⟨i,a⟩ ⟨j,b⟩
  by_cases h : i = j
  · subst j
    fin_cases a <;> fin_cases b <;>
      simp [liftProjector,liftPauli,projector,pauli] <;> ring
  · simp [liftProjector,liftPauli,h]

theorem born_bloch_linear (ρ : Matrix (κ × Fin 2) (κ × Fin 2) ℂ) (v : Bloch) :
    2 * (ρ * liftProjector v).trace.re = ρ.trace.re + inner ℝ (marginalBloch ρ) v := by
  have he := congrArg (fun X => (ρ * X).trace.re) (liftProjector_expansion (κ := κ) v)
  simp only [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Matrix.mul_add,
    Matrix.mul_one, Matrix.trace_add, Complex.add_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at he
  norm_num at he
  rw [he]
  simp [marginalBloch, PiLp.inner_apply, Fin.sum_univ_three]

theorem physical_unbiased_equalization {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {ρ : Matrix ((ι × Fin 3) × Fin 2) ((ι × Fin 3) × Fin 2) ℂ}
    (hρ : ρ.PosDef) (htr : ρ.trace = 1) :
    ∃ v : Bloch, ‖v‖ = 1 ∧ inner ℝ (marginalBloch ρ) v = 0 ∧
      (ρ * liftProjector v).trace.re = 1/2 ∧
      (ρ * liftProjector (-v)).trace.re = 1/2 ∧
      M4PhysicalGibbs.physicalGibbs (normalizedConditional ρ v) =
        M4PhysicalGibbs.physicalGibbs (normalizedConditional ρ (-v)) := by
  obtain ⟨v,hv,hu,hG⟩ := equalize_normalized_conditionals (marginalBloch ρ) hρ
  refine ⟨v,hv,hu,?_,?_,hG⟩
  · have h := born_bloch_linear ρ v
    rw [htr, Complex.one_re,hu,add_zero] at h
    linarith
  · have h := born_bloch_linear ρ (-v)
    rw [htr, Complex.one_re,inner_neg_right,hu,neg_zero,add_zero] at h
    linarith

#print axioms conditional_trace_born
#print axioms physical_unbiased_equalization
end PlatypusV2.M4PhysicalConditionals

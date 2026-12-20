module
public import PlatypusV2.M4Equalization
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
public import Mathlib.Analysis.Matrix.Order
public import PlatypusGibbsDensity

@[expose] public section
namespace PlatypusV2.M4PhysicalGibbs
open Matrix Set Filter
open scoped ComplexOrder Topology Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem continuousOn_matrix_log :
    ContinuousOn (cfc Real.log : Matrix ι ι ℂ → Matrix ι ι ℂ) {A | A.PosDef} := by
  refine ContinuousOn.cfc_of_mem_nhdsSet (s := Ioi (0:ℝ)) Real.log ?_
    continuousOn_id (fun _ hA => hA.isHermitian.isSelfAdjoint) ?_
  · apply (IsOpen.mem_nhdsSet isOpen_Ioi).mpr
    intro x hx
    rcases mem_iUnion.mp hx with ⟨A,hA⟩
    rcases mem_iUnion.mp hA with ⟨hpd,he⟩
    rw [hpd.isHermitian.spectrum_real_eq_range_eigenvalues] at he
    rcases he with ⟨i,rfl⟩
    exact hpd.eigenvalues_pos i
  · exact Real.continuousOn_log.mono (fun x hx => (ne_of_gt hx))

theorem continuousOn_matrix_exp :
    ContinuousOn (cfc Real.exp : Matrix ι ι ℂ → Matrix ι ι ℂ) {A | A.IsHermitian} := by
  exact ContinuousOn.cfc_of_mem_nhdsSet (s := univ) Real.exp univ_mem
    continuousOn_id (fun _ hA => hA.isSelfAdjoint) Real.continuous_exp.continuousOn

/-- Expectation over the discarded flat qutrit, without discarding the reference. -/
noncomputable def flatExpect (A : Matrix (ι × Fin 3) (ι × Fin 3) ℂ) : Matrix ι ι ℂ :=
  fun i j => (1/3 : ℂ) * ∑ q : Fin 3, A (i,q) (j,q)

omit [Fintype ι] [DecidableEq ι] in
theorem continuous_flatExpect : Continuous (flatExpect (ι := ι)) := by
  unfold flatExpect
  fun_prop

omit [Fintype ι] [DecidableEq ι] in
theorem flatExpect_hermitian {A : Matrix (ι × Fin 3) (ι × Fin 3) ℂ}
    (hA : A.IsHermitian) : (flatExpect A).IsHermitian := by
  ext i j
  have hs : star (1/3 : ℂ) = (1/3 : ℂ) := by simp
  simp only [Matrix.conjTranspose_apply, flatExpect, star_mul, star_sum, hs]
  rw [mul_comm (∑ q : Fin 3, star (A (j,q) (i,q)))]
  congr 1
  apply Finset.sum_congr rfl
  intro q _
  exact congrFun (congrFun hA (i,q)) (j,q)

noncomputable def physicalGibbs (A : Matrix (ι × Fin 3) (ι × Fin 3) ℂ) : ℝ :=
  (cfc Real.exp (flatExpect (cfc Real.log A))).trace.re

theorem continuousOn_physicalGibbs :
    ContinuousOn (physicalGibbs (ι := ι)) {A | A.PosDef} := by
  have hlog := continuousOn_matrix_log (ι := ι × Fin 3)
  have hflat := continuous_flatExpect.comp_continuousOn hlog
  have hmaps : MapsTo (fun X : Matrix (ι × Fin 3) (ι × Fin 3) ℂ =>
      flatExpect (cfc Real.log X)) {A | A.PosDef} {H | H.IsHermitian} := by
    intro A hA
    exact flatExpect_hermitian (cfc_predicate Real.log A).isHermitian
  have he := (continuousOn_matrix_exp (ι := ι)).comp hflat hmaps
  have ht : Continuous (fun X : Matrix ι ι ℂ => X.trace.re) := by
    unfold Matrix.trace
    fun_prop
  exact ht.comp_continuousOn he

open PlatypusMatrixLogWeights PlatypusTraceExpVariational PlatypusUnitaryTesting

theorem cfc_eq_spectralMatrix {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    cfc f A = spectralMatrix hA f := by
  rw [hA.cfc_eq]
  unfold spectralMatrix
  rw [expansion_eq_conjugate]
  simp [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply,
    Matrix.star_eq_conjTranspose, Function.comp_def]

theorem physicalGibbs_eq_matrix_formula
    {A : Matrix (ι × Fin 3) (ι × Fin 3) ℂ} (hA : A.PosDef) :
    physicalGibbs A = (matExp (flatExpect_hermitian
      (show (spectralMatrix hA.isHermitian Real.log).IsHermitian by
        rw [← cfc_eq_spectralMatrix]
        exact (cfc_predicate Real.log A).isHermitian))).trace.re := by
  unfold physicalGibbs matExp
  rw [← cfc_eq_spectralMatrix]
  congr 3
  exact congrArg flatExpect (cfc_eq_spectralMatrix hA.isHermitian Real.log)

/-- Composition with the actual finite-matrix retained flat-qutrit Gibbs
score. Feasibility means the normalized plus outcome is positive definite
on the unbiased axes; no assertion of continuity off that domain is needed. -/
theorem equalize_physicalGibbs
    (r : EuclideanSpace ℝ (Fin 3))
    (conditional : EuclideanSpace ℝ (Fin 3) →
      Matrix (ι × Fin 3) (ι × Fin 3) ℂ)
    (hc : ContinuousOn conditional {v | ‖v‖ = 1 ∧ inner ℝ r v = 0})
    (hp : ∀ v, ‖v‖ = 1 → inner ℝ r v = 0 → (conditional v).PosDef) :
    ∃ v : EuclideanSpace ℝ (Fin 3), ‖v‖ = 1 ∧ inner ℝ r v = 0 ∧
      physicalGibbs (conditional v) = physicalGibbs (conditional (-v)) := by
  apply PlatypusV2.M4Equalization.equalize_bloch_scores r
  exact continuousOn_physicalGibbs.comp hc (fun v hv => hp v hv.1 hv.2)

#print axioms continuousOn_physicalGibbs
#print axioms physicalGibbs_eq_matrix_formula
#print axioms equalize_physicalGibbs
end PlatypusV2.M4PhysicalGibbs

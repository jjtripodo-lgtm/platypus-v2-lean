module
public import PhysicalDPIInput
public import PlatypusSpectralEffects
public import Mathlib.Tactic.Ring

@[expose] public section
namespace HeterogeneousPlatypus
open PlatypusSpectralEffects
open scoped ComplexOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem effect_diagonal_re (P : Matrix Bool Bool ℂ) (hP : Effect P) (b : Bool) :
    (P b b).re ∈ Set.Icc (0:ℝ) 1 := by
  let e : Bool → ℂ := fun j => if j = b then 1 else 0
  have hn : sqNorm e = 1 := by cases b <;> simp [sqNorm, e]
  have hq : quad P e = P b b := by cases b <;> simp [quad, e]
  have hh := diag_test hP hn
  rwa [hq] at hh

theorem lift_general_effect (P : Matrix Bool Bool ℂ) (hP : Effect P) :
    Effect (liftEffect (ι := ι) P) := by
  intro z
  change (qForm (liftEffect P) z).re ∈ Set.Icc (0:ℝ) (sqNorm z)
  rw [liftEffect_qForm]
  have hterm (i : ι × Bool) :
      (star (z i) * P i.2 i.2 * z i).re = (P i.2 i.2).re * Complex.normSq (z i) := by
    have he : star (z i) * P i.2 i.2 * z i = P i.2 i.2 * (z i * star (z i)) := by ring
    rw [he]
    change (P i.2 i.2 * (z i * (starRingEnd ℂ) (z i))).re = _
    rw [Complex.mul_conj]
    simp [Complex.mul_re]
  change Complex.reAddGroupHom (∑ i, _) ∈ Set.Icc (0:ℝ) (sqNorm z)
  rw [map_sum]
  change (∑ i, (star (z i) * P i.2 i.2 * z i).re) ∈ Set.Icc (0:ℝ) (sqNorm z)
  simp only [hterm]
  refine ⟨Finset.sum_nonneg (fun i _ => mul_nonneg (effect_diagonal_re P hP i.2).1
      (Complex.normSq_nonneg _)), ?_⟩
  exact Finset.sum_le_sum (fun i _ => by
    simpa using mul_le_mul_of_nonneg_right (effect_diagonal_re P hP i.2).2 (Complex.normSq_nonneg (z i)))

theorem measurement_pairing (A : Matrix (ι × Bool) (ι × Bool) ℂ)
    (P : Matrix Bool Bool ℂ) :
    pairing A (liftEffect P) = pairing (measureSite A) P := by
  exact congrArg Complex.re (measurement_pair A P)

end HeterogeneousPlatypus
#print axioms HeterogeneousPlatypus.effect_diagonal_re
#print axioms HeterogeneousPlatypus.lift_general_effect
#print axioms HeterogeneousPlatypus.measurement_pairing

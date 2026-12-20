module
public import PhysicalDPIInput
public import PlatypusDiagonalFunctional

@[expose] public section
namespace HeterogeneousPlatypus
open PlatypusSpectralEffects PlatypusFrenkelEntropy
open scoped ComplexOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

open PlatypusDiagonalFunctional

theorem entropyDifference_realDiagonal {J : Type*} [Fintype J] [DecidableEq J]
    (a b : J → ℝ) (ha : (rd a).IsHermitian) (hb : (rd b).IsHermitian) :
    entropyDifference (rd a) (rd b) ha hb
      = (∑ j, a j * Real.log (a j)) - ∑ j, a j * Real.log (b j) := by
  unfold entropyDifference
  rw [spectral_diagonal, spectral_diagonal, rd_trace_mul, rd_trace_mul]
  rfl

omit [DecidableEq ι] in
theorem relativeEntropy_measureSite_exact [Nonempty ι]
    (W : Matrix ι ι ℂ) (hW : W.PosSemidef) (hw : W.trace = 1)
    (M : Matrix (ι × Bool) (ι × Bool) ℂ) (hM : M.PosDef) :
    entropyDifference (measureSite (pureLift W)) (measureSite M)
      (measureSite_posSemidef _ (pureLift_posSemidef W hW)).isHermitian
      (measureSite_posDef M hM).isHermitian = -Real.log (opTrace (siteBlock M false)).re := by
  let a : Bool → ℝ := fun b => if b then 0 else 1
  let b : Bool → ℝ := fun s => (opTrace (siteBlock M s)).re
  have hA : measureSite (pureLift W) = rd a := by
    rw [measureSite_pureLift]
    change opTrace W = 1 at hw
    rw [hw]
    ext i j
    cases i <;> cases j <;> simp [rd, a]
  have hB : measureSite M = rd b := by
    ext i j
    by_cases hij : i = j
    · subst j
      have hn : 0 ≤ opTrace (siteBlock M i) := by
        exact Finset.sum_nonneg (fun k _ => hM.posSemidef.diag_nonneg (i := (k,i)))
      have hi := (Complex.nonneg_iff.mp hn).2
      simp only [measureSite, Matrix.diagonal_apply_eq, rd, ite_true, b]
      exact Complex.ext rfl hi.symm
    · simp [measureSite, rd, hij]
  have he : ∀ (ha : (measureSite (pureLift W)).IsHermitian) (hb : (measureSite M).IsHermitian),
      entropyDifference _ _ ha hb = -Real.log (b false) := by
    rw [hA, hB]
    intro ha hb
    rw [entropyDifference_realDiagonal]
    simp [a]
  exact he _ _

end HeterogeneousPlatypus
#print axioms HeterogeneousPlatypus.entropyDifference_realDiagonal
#print axioms HeterogeneousPlatypus.relativeEntropy_measureSite_exact

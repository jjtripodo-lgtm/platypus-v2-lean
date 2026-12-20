module
public import PlatypusV2.PlaneFlagMatrices

@[expose] public section

open BigOperators Matrix
open scoped Kronecker ComplexOrder
namespace PlatypusV2.PlanePhysicalEntropy
open PlanePhysicalFlags PlaneSectorDensity PlaneFlagIndex PlaneFlagMass PlanePhysicalPosterior PlaneFlagMatrices
open PlanePhysicalPinch PlaneDependentEntropy PlaneQuantumBlock PlaneTensorEntropy
open TriangleMatrixEntropy M4SpectralEntropy HeterogeneousPlatypus
open PlatypusMatrixLogWeights PlatypusTraceExpVariational PlatypusOptimizerSpectrum
open PlatypusUnitaryTesting PlatypusGibbsDensity
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

theorem cfc_is_spectral_entropy {X : Type*} [Fintype X] [DecidableEq X]
    (A : Matrix X X ℂ) (hA : A.PosSemidef) :
    entropyCFC A = entropy A hA := by
  have hc : cfc Real.negMulLog A = spectralMatrix hA.1 Real.negMulLog := by
    rw [hA.1.cfc_eq]
    unfold spectralMatrix
    rw [expansion_eq_conjugate]
    simp [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply,
      Matrix.star_eq_conjTranspose, Function.comp_def]
  unfold entropyCFC entropy
  rw [hc,spectral_trace,Complex.re_sum]
  rfl

theorem entropy_zero {X : Type*} [Fintype X] [DecidableEq X]
    (A : Matrix X X ℂ) (hA : A.PosSemidef) (h : A=0) : entropy A hA = 0 := by
  subst A
  have hz : (0 : Matrix X X ℂ) = diagonal (fun _ => ((0:ℝ):ℂ)) := by simp
  have hh : Unitary.conjStarAlgAut ℂ _ 1 (0 : Matrix X X ℂ) =
      diagonal (fun _ => ((0:ℝ):ℂ)) := by simp
  rw [entropy_of_diagonalization hA 1 _ hh]
  simp

private theorem entropy_congr {X : Type*} [Fintype X] [DecidableEq X]
    (A C : Matrix X X ℂ) (hA : A.PosSemidef) (hC : C.PosSemidef) (h : A=C) :
    entropy A hA = entropy C hC := by
  subst C
  rfl

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {P Q : I → Type*} [∀ i, Fintype (P i)] [∀ i, Fintype (Q i)]
variable [∀ i, DecidableEq (P i)] [∀ i, DecidableEq (Q i)]

theorem physical_complement_entropy (q : ∀ i, P i ≃ Bool)
    (r t : ∀ i, Env (P i) (Q i) → ℂ) (lam : I → ℝ)
    (hl : ∀ i, 0 ≤ lam i) (hl' : ∀ i, lam i ≤ 1)
    (hr : ∀ i e, r i e * (starRingEnd ℂ) (r i e) =
      ((localWeight (lam i) false (!outside e) : ℝ) : ℂ)*t i e)
    (ρ : Matrix (Inputs P) (Inputs P) ℂ) (hρ : ρ.PosSemidef)
    (p : ∀ y : I → Bool, ActiveSite y → ℝ)
    (ht : ∀ y (i : ActiveSite y) (a : P i.1), t i.1 (Sum.inl a) = spinProb (p y) i (q i.1 a))
    (hp : ∀ y i, p y i ∈ Set.Icc (0:ℝ) 1)
    (hon : ∀ y (i : OutsideSite y) a, 0 ≤ t i.1 (Sum.inr a))
    (hot : ∀ y, 0 < flagMass ρ lam y → ∀ i : OutsideSite y,
      (∑ a : Q i.1, t i.1 (Sum.inr a)) = 1) :
    entropy _ (tensorEnv_psd r hρ) =
      ∑ y : I → Bool, (Real.negMulLog (flagMass ρ lam y) +
        flagMass ρ lam y*(entropyCFC (insideDensity q ρ lam y (p y)) +
          entropy _ (outsideDensity_psd t y (hon y)))) := by
  let M : Matrix (Envs P Q) (Envs P Q) ℂ := tensorEnv r ρ
  let B := joinedBlock q ρ lam t p
  let E := flagGlobalEquiv (Q := Q) q
  have hE : M.submatrix E E = Matrix.blockDiagonal' B :=
    physical_complement_reindex q r t lam hl hl' hr ρ hρ p ht
  have hD : (Matrix.blockDiagonal' B).PosSemidef := by
    rw [←hE]
    exact (tensorEnv_psd r hρ).submatrix E
  have hB (y : I → Bool) : (B y).PosSemidef := by
    let E_y : (InBasis y × OutBasis Q y) → (Σ z : I → Bool, InBasis z × OutBasis Q z) := fun u => ⟨y,u⟩
    have hh := hD.submatrix E_y
    have hsub : (Matrix.blockDiagonal' B).submatrix E_y E_y = B y := by
      ext i j
      exact Matrix.blockDiagonal'_apply_eq B y i j
    simpa only [hsub] using hh
  have hS : entropy _ (tensorEnv_psd r hρ) = entropy _ hD :=
    (entropy_reindex_equiv E (tensorEnv_psd r hρ) ((tensorEnv_psd r hρ).submatrix E)).symm.trans
      (entropy_congr (M.submatrix E E) (Matrix.blockDiagonal' B) ((tensorEnv_psd r hρ).submatrix E) hD hE)
  rw [hS,entropy_dependent_blocks B hB hD]
  apply Finset.sum_congr rfl
  intro y _
  have hn : 0 ≤ flagMass ρ lam y := Finset.sum_nonneg (fun z _ => jointMass_nonneg hρ hl hl' z y)
  rcases hn.eq_or_lt with h0 | hy
  · have hz : B y = 0 := by simp [B,joinedBlock,←h0]
    rw [entropy_zero _ _ hz,←h0]
    simp
  · let A := insideDensity q ρ lam y (p y)
    let D := outsideDensity t y
    have hA := insideDensity_psd q ρ hρ lam hl hl' y (p y) (hp y)
    have hAt := insideDensity_trace q ρ hρ lam y hy.ne' (p y)
    have hO := outsideDensity_psd t y (hon y)
    have hOt := outsideDensity_trace t y (hot y hy)
    have hK : (A ⊗ₖ D).PosSemidef := hA.kronecker hO
    have hKt : (A ⊗ₖ D).trace = 1 := by
      rw [Matrix.trace_kronecker,hAt,hOt,mul_one]
    have hsc := entropy_scaled_psd hK (flagMass ρ lam y) (hB y)
    change entropy ((flagMass ρ lam y : ℂ) • (A ⊗ₖ D)) (hB y) = _
    rw [hsc,hKt,Complex.one_re,one_mul,entropy_tensor_density hA hO hK hAt hOt,
      ←cfc_is_spectral_entropy _ hA]
    ring

#print axioms physical_complement_entropy
end PlatypusV2.PlanePhysicalEntropy

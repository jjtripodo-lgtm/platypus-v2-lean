module
public import PlatypusV2.PlaneFlagIndex
public import PlatypusV2.PlaneDependentEntropy
public import PlatypusV2.PlaneTensorEntropy
public import PlatypusV2.PlanePhysicalPinch

@[expose] public section
open BigOperators Matrix
open scoped ComplexOrder Kronecker
namespace PlatypusV2.PlaneFlagMatrices
open PlanePhysicalFlags PlaneFlagIdentification PlaneFlagJoin PlaneFlagIndex PlaneFlagMass
open PlaneSectorDensity PlanePhysicalPosterior PlaneOutsideFactor HeterogeneousPlatypus PlatypusSectorAverage
set_option linter.unusedSectionVars false
set_option maxHeartbeats 650000
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {P Q : I → Type*} [∀ i, Fintype (P i)] [∀ i, Fintype (Q i)]
variable [∀ i, DecidableEq (P i)] [∀ i, DecidableEq (Q i)]

def outsideDensity (t : ∀ i, Env (P i) (Q i) → ℂ) (y : I → Bool) :
    Matrix (OutBasis Q y) (OutBasis Q y) ℂ :=
  diagonal (fun v => ∏ i : OutsideSite y, t i.1 (Sum.inr (v i)))

theorem outsideDensity_psd (t : ∀ i, Env (P i) (Q i) → ℂ) (y : I → Bool)
    (ht : ∀ (i : OutsideSite y) (a : Q i.1), 0 ≤ t i.1 (Sum.inr a)) :
    (outsideDensity t y).PosSemidef := by
  apply Matrix.PosSemidef.diagonal
  intro v
  exact Finset.prod_nonneg (fun i _ => ht i (v i))

theorem outsideDensity_trace (t : ∀ i, Env (P i) (Q i) → ℂ) (y : I → Bool)
    (ht : ∀ i : OutsideSite y, (∑ a : Q i.1, t i.1 (Sum.inr a)) = 1) :
    (outsideDensity t y).trace = 1 := by
  unfold outsideDensity Matrix.trace Matrix.diag
  simp only [Matrix.diagonal_apply_eq]
  rw [← Fintype.prod_sum (fun (i : OutsideSite y) (a : Q i.1) => t i.1 (Sum.inr a))]
  simp [ht]

theorem outside_entries_join (q : ∀ i, P i ≃ Bool) (t : ∀ i, Env (P i) (Q i) → ℂ)
    (y : I → Bool) (a b : InBasis y) (u v : OutBasis Q y) :
    (∏ i, outsideEntry (t i) (joinBasis q y a u i) (joinBasis q y b v i)) =
      outsideDensity t y u v := by
  classical
  let g := fun i => outsideEntry (t i) (joinBasis q y a u i) (joinBasis q y b v i)
  change (∏ i, g i) = _
  rw [← Finset.prod_filter_of_ne (p := fun i => y i=false)]
  · rw [Finset.prod_subtype (p := fun i => y i=false) _ (fun i => Finset.mem_filter_univ i)]
    have hentry (i : OutsideSite y) :
        g i.1 = if u i=v i then t i.1 (Sum.inr (u i)) else 0 := by
      simp [g,joinBasis,i.2,outsideEntry, outside]
    simp_rw [hentry]
    by_cases h : u=v
    · subst v
      simp [outsideDensity]
    · have hw : ∃ i, u i ≠ v i := by
        by_contra! hc
        exact h (funext hc)
      obtain ⟨i,hi⟩ := hw
      rw [show (∏ j : OutsideSite y, if u j=v j then t j.1 (Sum.inr (u j)) else 0) = 0 from
        Finset.prod_eq_zero (f := fun j : OutsideSite y =>
          if u j=v j then t j.1 (Sum.inr (u j)) else 0) (Finset.mem_univ i) (by simp [hi])]
      simp [outsideDensity,h]
  · intro i _ hne
    by_contra hy
    have hh : y i=true := by cases h : y i <;> simp_all
    exact hne (by simp [g,joinBasis,hh,outsideEntry,outside])

noncomputable def insideDensity (q : ∀ i, P i ≃ Bool)
    (ρ : Matrix (Inputs P) (Inputs P) ℂ) (lam : I → ℝ)
    (y : I → Bool) (p : ActiveSite y → ℝ) : Matrix (InBasis y) (InBasis y) ℂ :=
  arbitrarySectorMixture p (posteriorQubitMass ρ lam y) (posteriorQubitState q ρ lam y)

theorem insideDensity_psd (q : ∀ i, P i ≃ Bool)
    (ρ : Matrix (Inputs P) (Inputs P) ℂ) (hρ : ρ.PosSemidef) (lam : I → ℝ)
    (hl : ∀ i, 0 ≤ lam i) (hl' : ∀ i, lam i ≤ 1)
    (y : I → Bool) (p : ActiveSite y → ℝ) (hp : ∀ i, p i ∈ Set.Icc 0 1) :
    (insideDensity q ρ lam y p).PosSemidef := by
  exact arbitrarySectorMixture_psd p hp _ (fun S => postMass_nonneg hρ hl hl' _ _) _
    (fun S => (posteriorQubitState_psd_trace q ρ hρ lam y S).1)

theorem insideDensity_trace (q : ∀ i, P i ≃ Bool)
    (ρ : Matrix (Inputs P) (Inputs P) ℂ) (hρ : ρ.PosSemidef) (lam : I → ℝ)
    (y : I → Bool) (hy : flagMass ρ lam y ≠ 0) (p : ActiveSite y → ℝ) :
    (insideDensity q ρ lam y p).trace = 1 :=
  arbitrarySectorMixture_trace p _ (posteriorQubitMass_normalizes ρ lam y hy) _
    (fun S => (posteriorQubitState_psd_trace q ρ hρ lam y S).2)

noncomputable def joinedBlock (q : ∀ i, P i ≃ Bool)
    (ρ : Matrix (Inputs P) (Inputs P) ℂ) (lam : I → ℝ)
    (t : ∀ i, Env (P i) (Q i) → ℂ) (p : ∀ y : I → Bool, ActiveSite y → ℝ) (y : I → Bool) :
    Matrix (InBasis y × OutBasis Q y) (InBasis y × OutBasis Q y) ℂ :=
  (flagMass ρ lam y : ℂ) • (insideDensity q ρ lam y (p y) ⊗ₖ outsideDensity t y)

theorem physical_complement_reindex (q : ∀ i, P i ≃ Bool)
    (r t : ∀ i, Env (P i) (Q i) → ℂ) (lam : I → ℝ)
    (hl : ∀ i, 0 ≤ lam i) (hl' : ∀ i, lam i ≤ 1)
    (hr : ∀ i e, r i e * (starRingEnd ℂ) (r i e) =
      ((localWeight (lam i) false (!outside e) : ℝ) : ℂ)*t i e)
    (ρ : Matrix (Inputs P) (Inputs P) ℂ) (hρ : ρ.PosSemidef)
    (p : ∀ y : I → Bool, ActiveSite y → ℝ)
    (ht : ∀ y (i : ActiveSite y) (a : P i.1), t i.1 (Sum.inl a) = spinProb (p y) i (q i.1 a)) :
    Matrix.submatrix (tensorEnv r ρ : Matrix (Envs P Q) (Envs P Q) ℂ) (flagGlobalEquiv q)
      (flagGlobalEquiv q) = Matrix.blockDiagonal' (joinedBlock q ρ lam t p) := by
  apply Matrix.ext
  rintro ⟨y,a,u⟩ ⟨z,b,v⟩
  change tensorEnv r ρ (joinBasis q y a u) (joinBasis q z b v) =
    Matrix.blockDiagonal' (joinedBlock q ρ lam t p) ⟨y,a,u⟩ ⟨z,b,v⟩
  by_cases hz : y=z
  · subst z
    rw [Matrix.blockDiagonal'_apply_eq]
    rw [physical_flag_qubit_mixture q r t lam hl hl' hr ρ hρ y (p y) (ht y) _ _
      (joinBasis_flag q y a u) (joinBasis_flag q y b v)]
    rw [outside_entries_join,physSpin_joinBasis,physSpin_joinBasis]
    simp only [joinedBlock,Matrix.smul_apply,smul_eq_mul,Matrix.kronecker_apply]
    unfold insideDensity
    ring
  · rw [Matrix.blockDiagonal'_apply_ne _ _ _ hz]
    apply tensorEnv_block_diagonal
    intro h
    apply hz
    rw [←joinBasis_flag q y a u,←joinBasis_flag q z b v]
    exact funext (fun i => congrArg (! ·) (congrFun h i))

#print axioms physical_complement_reindex
end PlatypusV2.PlaneFlagMatrices

module
public import PlatypusV2.PlaneQubitCoordinate
public import PlatypusV2.PlanePhysicalPosterior

@[expose] public section

open BigOperators Matrix
open scoped ComplexOrder
namespace PlatypusV2.PlaneFlagJoin
open PlanePhysicalFlags PlaneFlagIdentification PlaneSectorDensity PlaneSectorRecovery
open PlanePhysicalPosterior PlaneOutsideFactor PlaneQubitCoordinate HeterogeneousPlatypus PlatypusSectorAverage
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {P Q : I → Type*} [∀ i, Fintype (P i)] [∀ i, Fintype (Q i)]
variable [∀ i, DecidableEq (P i)] [∀ i, DecidableEq (Q i)]

def feasible (y z : I → Bool) : Prop := ∀ i, z i=true → y i=true
instance (y z : I → Bool) : Decidable (feasible y z) := Fintype.decidableForallFintype

def lowerActivity (y z : I → Bool) : Finset (ActiveSite y) :=
  Finset.univ.filter (fun i => z i.1 = true)

theorem lift_lowerActivity (y z : I → Bool) (h : feasible y z) :
    liftActivity y (lowerActivity y z) = z := by
  funext i
  by_cases hy : y i=true
  · cases hz : z i <;> simp [liftActivity,lowerActivity,hy,hz]
  · have hn : z i = false := by
      cases hz : z i
      · rfl
      · exact False.elim (hy (h i hz))
    simp [liftActivity,hy,hn]

theorem lower_liftActivity (y : I → Bool) (S : Finset (ActiveSite y)) :
    lowerActivity y (liftActivity y S) = S := by
  ext i
  simp [lowerActivity,active_mem_lift]

def feasibleEquiv (y : I → Bool) : Finset (ActiveSite y) ≃ {z // feasible y z} where
  toFun S := ⟨liftActivity y S, fun _ hi => liftActivity_feasible y S hi⟩
  invFun z := lowerActivity y z.1
  left_inv := lower_liftActivity y
  right_inv z := Subtype.ext (lift_lowerActivity y z.1 z.2)

theorem sum_feasible (y : I → Bool) (f : (I → Bool) → ℂ)
    (hf : ∀ z, ¬feasible y z → f z=0) :
    (∑ z, f z) = ∑ S : Finset (ActiveSite y), f (liftActivity y S) := by
  classical
  calc
    _ = ∑ z : (I → Bool), if feasible y z then f z else 0 := by
      apply Finset.sum_congr rfl
      intro z _
      by_cases hz : feasible y z <;> simp [hz,hf]
    _ = ∑ z : {z // feasible y z}, f z.1 := by
      rw [← Finset.sum_filter]
      exact Finset.sum_subtype (Finset.univ.filter (feasible y)) (fun z => Finset.mem_filter_univ z) f
    _ = _ := (Equiv.sum_comp (feasibleEquiv y) (fun z => f z.1)).symm

noncomputable def posteriorQubitMass (ρ : Matrix (Inputs P) (Inputs P) ℂ) (lam : I → ℝ)
    (y : I → Bool) (S : Finset (ActiveSite y)) : ℝ :=
  postMass ρ lam (liftActivity y S) y

omit [(i : I) → DecidableEq (P i)] in
theorem infeasible_post_zero (ρ : Matrix (Inputs P) (Inputs P) ℂ) (lam : I → ℝ)
    (y z : I → Bool) (h : ¬feasible y z) : postMass ρ lam z y=0 := by
  have hh : ∃ i, z i=true ∧ y i≠true := by
    by_contra! hc
    exact h hc
  obtain ⟨i,hz,hy⟩ := hh
  cases hy' : y i
  · exact postMass_infeasible_zero ρ lam z y i hz hy'
  · exact False.elim (hy hy')

omit [(i : I) → DecidableEq (P i)] in
theorem posteriorQubitMass_normalizes (ρ : Matrix (Inputs P) (Inputs P) ℂ)
    (lam : I → ℝ) (y : I → Bool) (hy : flagMass ρ lam y ≠ 0) :
    (∑ S, posteriorQubitMass ρ lam y S) = 1 := by
  have hsum := sum_feasible y (fun z => (postMass ρ lam z y : ℂ)) (fun z hz => by
    rw [infeasible_post_zero ρ lam y z hz,Complex.ofReal_zero])
  have hc := congrArg Complex.re hsum
  have hr : (∑ z : I → Bool, postMass ρ lam z y) = ∑ S : Finset (ActiveSite y),
      postMass ρ lam (liftActivity y S) y := by
    simpa [map_sum Complex.reAddGroupHom] using hc
  rw [←postMass_normalizes ρ lam y hy,hr]
  rfl

noncomputable def posteriorQubitState (q : ∀ i, P i ≃ Bool)
    (ρ : Matrix (Inputs P) (Inputs P) ℂ) (lam : I → ℝ)
    (y : I → Bool) (S : Finset (ActiveSite y)) : Matrix (Spin S) (Spin S) ℂ :=
  if 0 < posteriorQubitMass ρ lam y S then
    flagsMatrix q y S (normalized (liftActivity y S) ρ)
  else alignmentChosenProjector S

theorem posteriorQubitState_psd_trace (q : ∀ i, P i ≃ Bool)
    (ρ : Matrix (Inputs P) (Inputs P) ℂ) (hρ : ρ.PosSemidef) (lam : I → ℝ)
    (y : I → Bool) (S : Finset (ActiveSite y)) :
    (posteriorQubitState q ρ lam y S).PosSemidef ∧
      (posteriorQubitState q ρ lam y S).trace = 1 := by
  by_cases hz : 0 < posteriorQubitMass ρ lam y S
  · have ⟨hP,hT⟩ := posterior_sector_is_density hρ (liftActivity y S) y hz
    simp only [posteriorQubitState, hz, ite_true]
    exact ⟨flagsMatrix_psd _ _ _ hP, by rw [flagsMatrix_trace]; exact hT⟩
  · simp only [posteriorQubitState, hz, ite_false]
    exact ⟨alignmentChosenProjector_psd _, alignmentChosenProjector_trace _⟩

/-- The physical flag block's inside factor is precisely the actual
qubit posterior mixture, not merely a matrix with matching diagonal. -/
theorem physical_flag_qubit_mixture (q : ∀ i, P i ≃ Bool)
    (r t : ∀ i, Env (P i) (Q i) → ℂ) (lam : I → ℝ)
    (hl : ∀ i, 0 ≤ lam i) (hl' : ∀ i, lam i ≤ 1)
    (hr : ∀ i e, r i e * (starRingEnd ℂ) (r i e) =
      ((PlaneFlagMass.localWeight (lam i) false (!outside e) : ℝ) : ℂ)*t i e)
    (ρ : Matrix (Inputs P) (Inputs P) ℂ) (hρ : ρ.PosSemidef)
    (y : I → Bool) (p : ActiveSite y → ℝ)
    (ht : ∀ i : ActiveSite y, ∀ a : P i.1, t i.1 (Sum.inl a) = spinProb p i (q i.1 a))
    (e f : Envs P Q) (he : insideFlag e = y) (hf : insideFlag f = y) :
    tensorEnv r ρ e f = (∏ i, outsideEntry (t i) (e i) (f i)) * (flagMass ρ lam y : ℂ) *
      arbitrarySectorMixture p (posteriorQubitMass ρ lam y) (posteriorQubitState q ρ lam y)
        (physSpin q y e he) (physSpin q y f hf) := by
  rw [physical_posterior_block r t lam hl hl' hr ρ hρ e f,he]
  congr 1
  rw [sum_feasible y _ (fun z hz => by simp [infeasible_post_zero ρ lam y z hz])]
  simp only [arbitrarySectorMixture,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro S _
  by_cases h : 0 < posteriorQubitMass ρ lam y S
  · rw [show posteriorQubitMass ρ lam y S = postMass ρ lam (liftActivity y S) y from rfl]
    simp only [posteriorQubitState,h,ite_true]
    rw [liftedSector_eq_weightedLift q y S t p ht e f he hf]
  · have hn := postMass_nonneg hρ hl hl' (liftActivity y S) y
    have hz : posteriorQubitMass ρ lam y S = 0 := le_antisymm (le_of_not_gt h) hn
    have hz' : postMass ρ lam (liftActivity y S) y = 0 := hz
    simp [hz,hz']

#print axioms posteriorQubitMass_normalizes
#print axioms posteriorQubitState_psd_trace
#print axioms physical_flag_qubit_mixture
end PlatypusV2.PlaneFlagJoin

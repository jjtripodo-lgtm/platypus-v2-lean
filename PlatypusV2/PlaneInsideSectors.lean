module
public import PlatypusV2.PlaneOutsideFactor

@[expose] public section

open BigOperators
namespace PlatypusV2.PlaneInsideSectors
open PlanePhysicalFlags PlaneFlagIdentification PlaneFlagMass PlaneOutsideFactor

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {P Q : I → Type*} [∀ i, Fintype (P i)] [∀ i, Fintype (Q i)]
variable [∀ i, DecidableEq (P i)] [∀ i, DecidableEq (Q i)]

/-- Unnormalized inside sector: no division by an activity or flag mass
is built into this definition. -/
def insideSector (t : ∀ i, Env (P i) (Q i) → ℂ)
    (ρ : Matrix (Inputs P) (Inputs P) ℂ) (z : I → Bool) (e f : Envs P Q) : ℂ :=
  ∑ a : Inputs P, ∑ a' : Inputs P,
    if activity a=z ∧ activity a'=z then
      (∏ i, insideEntry (t i) (e i) (f i) (a i) (a' i))*ρ a a' else 0

omit [(i : I) → Fintype (Q i)] in
/-- Exact regrouping by the actual input active-sector labels. For the
inside positions, the local component is reset-padded on an inactive site
and the input matrix entry on an active site. -/
theorem inOperator_sector_sum (t : ∀ i, Env (P i) (Q i) → ℂ) (lam : I → ℝ)
    (ρ : Matrix (Inputs P) (Inputs P) ℂ) (e f : Envs P Q) :
    inOperator t lam (activityPinch ρ) e f =
      ∑ z : I → Bool, ((kernel lam z (insideFlag e) : ℝ) : ℂ) * insideSector t ρ z e f := by
  classical
  unfold inOperator insideSector
  simp_rw [Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a' _
  by_cases h : activity a = activity a'
  · simp [activityPinch,h,mul_ite]
    rw [mul_assoc]
  · have ht (z : I → Bool) : ¬(activity a = z ∧ activity a' = z) :=
      fun hz => h (hz.1.trans hz.2.symm)
    simp [activityPinch,h,ht]

/-- Exact physical complement block decomposition, as matrix entries.
The inside sector remains unnormalized so impossible branches are covered. -/
theorem physical_flag_sector_decomposition (r t : ∀ i, Env (P i) (Q i) → ℂ) (lam : I → ℝ)
    (hr : ∀ i e, r i e * (starRingEnd ℂ) (r i e) =
      ((localWeight (lam i) false (!outside e) : ℝ) : ℂ)*t i e)
    (ρ : Matrix (Inputs P) (Inputs P) ℂ) (e f : Envs P Q) :
    tensorEnv r ρ e f = (∏ i, outsideEntry (t i) (e i) (f i)) *
      ∑ z : I → Bool, ((kernel lam z (insideFlag e) : ℝ) : ℂ) * insideSector t ρ z e f := by
  rw [← tensorEnv_activity_pinch, physical_outside_tensor_factor r t lam hr, inOperator_sector_sum]

#print axioms inOperator_sector_sum
#print axioms physical_flag_sector_decomposition
end PlatypusV2.PlaneInsideSectors

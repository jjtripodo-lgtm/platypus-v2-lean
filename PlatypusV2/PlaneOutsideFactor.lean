module
public import PlatypusV2.PlaneFlagIdentification

@[expose] public section

open BigOperators
namespace PlatypusV2.PlaneOutsideFactor
open PlanePhysicalFlags PlaneFlagIdentification PlaneFlagMass

section Site
variable {P Q : Type*} [DecidableEq P] [DecidableEq Q]

def outsideEntry (t : Env P Q → ℂ) (e f : Env P Q) : ℂ :=
  if outside e then (if e=f then t e else 0) else 1

def insideEntry (t : Env P Q → ℂ) (e f : Env P Q) (a a' : In P) : ℂ :=
  if outside e then (if !active a && !active a' then 1 else 0) else component t e f a a'

theorem component_splits (t : Env P Q → ℂ) (e f : Env P Q) (a a' : In P) :
    component t e f a a' = outsideEntry t e f * insideEntry t e f a a' := by
  cases e with
  | inl e => simp [outsideEntry,insideEntry,outside]
  | inr e => cases a <;> cases a' <;> simp [outsideEntry,insideEntry,outside,active,component]
end Site

section Tensor
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {P Q : I → Type*} [∀ i, Fintype (P i)] [∀ i, Fintype (Q i)]
variable [∀ i, DecidableEq (P i)] [∀ i, DecidableEq (Q i)]

noncomputable def inOperator (t : ∀ i, Env (P i) (Q i) → ℂ) (lam : I → ℝ)
    (ρ : Matrix (Inputs P) (Inputs P) ℂ) (e f : Envs P Q) : ℂ :=
  ∑ a : Inputs P, ∑ a' : Inputs P,
    ((kernel lam (activity a) (insideFlag e) : ℝ) : ℂ) *
      (∏ i, insideEntry (t i) (e i) (f i) (a i) (a' i))*ρ a a'

theorem physical_outside_tensor_factor (r t : ∀ i, Env (P i) (Q i) → ℂ) (lam : I → ℝ)
    (hr : ∀ i e, r i e * (starRingEnd ℂ) (r i e) =
      ((localWeight (lam i) false (!outside e) : ℝ) : ℂ)*t i e)
    (ρ : Matrix (Inputs P) (Inputs P) ℂ) (e f : Envs P Q) :
    tensorEnv r ρ e f = (∏ i, outsideEntry (t i) (e i) (f i))*inOperator t lam ρ e f := by
  rw [weighted_flag_operator r t lam hr]
  unfold inOperator
  simp_rw [component_splits,Finset.prod_mul_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro a' _
  ring

omit [(i : I) → Fintype (Q i)] in
/-- On each one flag, the in-operator does not depend on any outside basis
indices. Thus the physical flag block entries are genuine tensor-product
entries, not merely an entropy identity. -/
theorem inOperator_independent_outside (t : ∀ i, Env (P i) (Q i) → ℂ) (lam : I → ℝ)
    (ρ : Matrix (Inputs P) (Inputs P) ℂ) (e f e' f' : Envs P Q)
    (hy : insideFlag e = insideFlag e')
    (hin : ∀ i, insideFlag e i = true → e i=e' i ∧ f i=f' i) :
    inOperator t lam ρ e f = inOperator t lam ρ e' f' := by
  unfold inOperator
  rw [hy]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro a' _
  congr 2
  apply Finset.prod_congr rfl
  intro i _
  have hi := congrFun hy i
  by_cases ho : outside (e i) = true
  · have ho' : outside (e' i) = true := by
      change (!outside (e i)) = (!outside (e' i)) at hi
      rw [ho] at hi
      simpa using hi.symm
    simp [insideEntry,ho,ho']
  · have hh : insideFlag e i = true := by
      change (!outside (e i)) = true
      simpa using ho
    obtain ⟨he,hf⟩ := hin i hh
    rw [he,hf]

#print axioms component_splits
#print axioms physical_outside_tensor_factor
#print axioms inOperator_independent_outside
end Tensor
end PlatypusV2.PlaneOutsideFactor

module
public import PlatypusV2.PlanePhysicalFlags
public import PlatypusV2.PlaneFlagMass

@[expose] public section

open BigOperators
namespace PlatypusV2.PlaneFlagIdentification
open PlanePhysicalFlags PlaneFlagMass

section Site
variable {P Q : Type*} [Fintype P] [Fintype Q] [DecidableEq P] [DecidableEq Q]

/-- The coefficient of the normalized conditional environment: a diagonal
reset on an idle site, or the same active qubit degrees of freedom. -/
def component (t : Env P Q → ℂ) (e f : Env P Q) (a a' : In P) : ℂ :=
  match a,a' with
  | Sum.inl _,Sum.inl _ => if e=f then t e else 0
  | Sum.inr p,Sum.inr q => if e=Sum.inl p ∧ f=Sum.inl q then 1 else 0
  | _,_ => 0

theorem local_flag_factor (r t : Env P Q → ℂ) (lam : ℝ)
    (hr : ∀ e, r e * (starRingEnd ℂ) (r e) =
      ((localWeight lam false (!outside e) : ℝ) : ℂ)*t e)
    (e f : Env P Q) (a a' : In P) :
    localEnv r e f a a' =
      ((localWeight lam (active a) (!outside e) : ℝ) : ℂ) * component t e f a a' := by
  cases a with
  | inl u =>
    cases a' with
    | inl v =>
      rw [env_idle_idle]
      by_cases h : e=f <;> simp [h,hr,component,active]
    | inr v => simp [component]
  | inr u =>
    cases a' with
    | inl v => simp [component]
    | inr v =>
      rw [env_active_active]
      by_cases h : e=Sum.inl u ∧ f=Sum.inl v
      · simp [h,component,active,localWeight,outside]
      · simp [h,component]
end Site

section Tensor
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {P Q : I → Type*} [∀ i, Fintype (P i)] [∀ i, Fintype (Q i)]
variable [∀ i, DecidableEq (P i)] [∀ i, DecidableEq (Q i)]

def insideFlag (e : Envs P Q) : I → Bool := fun i => !outside (e i)

/-- Exact physical flag-weight/conditional-operator identification before
sector normalization, for arbitrary entangled or mixed input and all sites
simultaneously. The factor kernel is the same finite flag probability
already used in the Jensen/posterior theorem. The diagonal reset split
relation supports endpoint zero-weight blocks. -/
theorem weighted_flag_operator (r t : ∀ i, Env (P i) (Q i) → ℂ) (lam : I → ℝ)
    (hr : ∀ i e, r i e * (starRingEnd ℂ) (r i e) =
      ((localWeight (lam i) false (!outside e) : ℝ) : ℂ)*t i e)
    (ρ : Matrix (Inputs P) (Inputs P) ℂ) (e f : Envs P Q) :
    tensorEnv r ρ e f = ∑ a : Inputs P, ∑ a' : Inputs P,
      ((kernel lam (activity a) (insideFlag e) : ℝ) : ℂ) *
        (∏ i, component (t i) (e i) (f i) (a i) (a' i)) * ρ a a' := by
  rw [tensorEnv_factorization]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro a' _
  simp_rw [local_flag_factor _ _ _ (hr _)]
  rw [Finset.prod_mul_distrib]
  simp [kernel,insideFlag,activity]

omit [DecidableEq I] [(i : I) → Fintype (P i)] [(i : I) → Fintype (Q i)] in
/-- Entries of the outside factors never see an active input at their site. -/
theorem component_outside_active_zero (t : ∀ i, Env (P i) (Q i) → ℂ)
    (e f : Envs P Q) (a a' : Inputs P) (i : I)
    (he : insideFlag e i = false) (ha : activity a i = true) :
    (∏ j, component (t j) (e j) (f j) (a j) (a' j)) = 0 := by
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  cases h : e i with
  | inl u => simp [insideFlag,h,outside] at he
  | inr u =>
    cases h' : a i with
    | inl v => simp [activity,h',active] at ha
    | inr v =>
      cases a' i <;> simp [component]

#print axioms local_flag_factor
#print axioms weighted_flag_operator
#print axioms component_outside_active_zero
end Tensor
end PlatypusV2.PlaneFlagIdentification

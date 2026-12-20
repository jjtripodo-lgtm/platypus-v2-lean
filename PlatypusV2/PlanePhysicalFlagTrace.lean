module
public import Mathlib.LinearAlgebra.Matrix.Trace
public import PlatypusV2.PlaneFlagIdentification

@[expose] public section

open BigOperators
namespace PlatypusV2.PlanePhysicalFlagTrace
open PlanePhysicalFlags PlaneFlagIdentification PlaneFlagMass

section Site
variable {P Q : Type*} [Fintype P] [Fintype Q] [DecidableEq P] [DecidableEq Q]

/-- Partial trace of one normalized reset flag, without conditioning on a
possibly null event. -/
theorem local_flag_trace (r : Env P Q → ℂ) (lam : ℝ)
    (hin : (∑ p : P, r (Sum.inl p) * (starRingEnd ℂ) (r (Sum.inl p))) = (lam : ℂ))
    (hout : (∑ q : Q, r (Sum.inr q) * (starRingEnd ℂ) (r (Sum.inr q))) = ((1-lam : ℝ) : ℂ))
    (b : Bool) (a a' : In P) :
    (∑ e : Env P Q, if (!outside e)=b then localEnv r e e a a' else 0) =
      if a=a' then ((localWeight lam (active a) b : ℝ) : ℂ) else 0 := by
  cases a <;> cases a'
  case inl.inl u v =>
    cases u; cases v
    cases b <;> simp [Fintype.sum_sum_type, env_idle_idle, outside, active, localWeight, hin, hout]
  case inr.inr u v =>
    by_cases hh : u=v
    · subst v
      cases b <;> simp [Fintype.sum_sum_type, env_active_active, outside, active, localWeight]
    · cases b <;> simp [Fintype.sum_sum_type, env_active_active, outside, hh]
  all_goals simp
end Site

section Tensor
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {P Q : I → Type*} [∀ i, Fintype (P i)] [∀ i, Fintype (Q i)]
variable [∀ i, DecidableEq (P i)] [∀ i, DecidableEq (Q i)]

theorem flag_trace_kernel (r : ∀ i, Env (P i) (Q i) → ℂ) (lam : I → ℝ)
    (hin : ∀ i, (∑ p : P i, r i (Sum.inl p) * (starRingEnd ℂ) (r i (Sum.inl p))) =
      (lam i : ℂ))
    (hout : ∀ i, (∑ q : Q i, r i (Sum.inr q) * (starRingEnd ℂ) (r i (Sum.inr q))) =
      ((1-lam i : ℝ) : ℂ))
    (a a' : Inputs P) (y : I → Bool) :
    (∑ e : Envs P Q, if insideFlag e=y then
      ∏ i, localEnv (r i) (e i) (e i) (a i) (a' i) else 0) =
      if a=a' then ((kernel lam (activity a) y : ℝ) : ℂ) else 0 := by
  classical
  let g : ∀ i, Env (P i) (Q i) → ℂ := fun i x =>
    if (!outside x)=y i then localEnv (r i) x x (a i) (a' i) else 0
  have hlocal (e : Envs P Q) :
      (if insideFlag e=y then ∏ i, localEnv (r i) (e i) (e i) (a i) (a' i) else 0) =
        ∏ i, g i (e i) := by
    by_cases h : insideFlag e=y
    · simp only [h,ite_true]
      apply Finset.prod_congr rfl
      intro i _
      have hi := congrFun h i
      simp only [insideFlag] at hi
      simp only [g,hi,ite_true]
    · have hh : ∃ i, (!outside (e i)) ≠ y i := by
        by_contra! hc
        exact h (funext hc)
      obtain ⟨i,hi⟩ := hh
      have hz := Finset.prod_eq_zero (f := fun j => g j (e j)) (Finset.mem_univ i)
        (show g i (e i) = 0 by simp only [g,hi,ite_false])
      simp [h,hz]
  simp_rw [hlocal]
  rw [← Fintype.prod_sum g]
  dsimp only [g]
  simp_rw [local_flag_trace _ _ (hin _) (hout _)]
  by_cases h : a=a'
  · subst a'
    simp [kernel,activity]
  · have hh : ∃ i, a i ≠ a' i := by
      by_contra! hc
      exact h (funext hc)
    obtain ⟨i,hi⟩ := hh
    have hz := Finset.prod_eq_zero
      (f := fun j => if a j=a' j then ((localWeight (lam j) (active (a j)) (y j) : ℝ) : ℂ) else 0)
      (Finset.mem_univ i) (by simp [hi])
    simp [h,hz]

/-- The actual spectral flag projector has trace equal to the classical
flag mass, using only the diagonal input weights, even for entangled input. -/
theorem physical_flag_trace (r : ∀ i, Env (P i) (Q i) → ℂ) (lam : I → ℝ)
    (hin : ∀ i, (∑ p : P i, r i (Sum.inl p) * (starRingEnd ℂ) (r i (Sum.inl p))) = (lam i : ℂ))
    (hout : ∀ i, (∑ q : Q i, r i (Sum.inr q) * (starRingEnd ℂ) (r i (Sum.inr q))) = ((1-lam i : ℝ) : ℂ))
    (ρ : Matrix (Inputs P) (Inputs P) ℂ) (y : I → Bool) :
    (∑ e : Envs P Q, if insideFlag e=y then tensorEnv r ρ e e else 0) =
      ∑ a : Inputs P, ((kernel lam (activity a) y : ℝ) : ℂ) * ρ a a := by
  classical
  simp only [tensorEnv_factorization]
  have hdist (e : Envs P Q) :
      (if insideFlag e=y then ∑ a : Inputs P, ∑ a' : Inputs P,
        (∏ i, localEnv (r i) (e i) (e i) (a i) (a' i))*ρ a a' else 0) =
      ∑ a : Inputs P, ∑ a' : Inputs P,
        (if insideFlag e=y then ∏ i, localEnv (r i) (e i) (e i) (a i) (a' i) else 0) * ρ a a' := by
    by_cases h : insideFlag e=y <;> simp [h]
  simp_rw [hdist]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul,flag_trace_kernel r lam hin hout]
  simp [ite_mul]

theorem tensorEnv_trace_preserved (r : ∀ i, Env (P i) (Q i) → ℂ) (lam : I → ℝ)
    (hin : ∀ i, (∑ p : P i, r i (Sum.inl p) * (starRingEnd ℂ) (r i (Sum.inl p))) = (lam i : ℂ))
    (hout : ∀ i, (∑ q : Q i, r i (Sum.inr q) * (starRingEnd ℂ) (r i (Sum.inr q))) = ((1-lam i : ℝ) : ℂ))
    (ρ : Matrix (Inputs P) (Inputs P) ℂ) :
    (∑ e : Envs P Q, tensorEnv r ρ e e) = ρ.trace := by
  classical
  calc
    _ = ∑ y : I → Bool, ∑ e : Envs P Q,
        if insideFlag e=y then tensorEnv r ρ e e else 0 := by
      rw [Finset.sum_comm]
      simp
    _ = ∑ y : I → Bool, ∑ a : Inputs P,
        ((kernel lam (activity a) y : ℝ) : ℂ) * ρ a a := by
      simp_rw [physical_flag_trace r lam hin hout]
    _ = ρ.trace := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_mul]
      have hh (a : Inputs P) : (∑ y : I → Bool, ((kernel lam (activity a) y : ℝ) : ℂ)) = 1 := by
        exact_mod_cast kernel_normalizes lam (activity a)
      simp [hh, Matrix.trace, Matrix.diag]

#print axioms tensorEnv_trace_preserved
#print axioms local_flag_trace
#print axioms flag_trace_kernel
#print axioms physical_flag_trace
end Tensor
end PlatypusV2.PlanePhysicalFlagTrace

module
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic.Ring

@[expose] public section

open BigOperators
open scoped Matrix
namespace PlatypusV2.PlanePhysicalFlags

section Site
variable {P Q : Type*} [Fintype P] [Fintype Q] [DecidableEq P] [DecidableEq Q]

abbrev In (P : Type*) := Unit ⊕ P
abbrev Env (P Q : Type*) := P ⊕ Q
abbrev Recv (P Q : Type*) := Env P Q ⊕ Unit

/-- Physical Stinespring coefficients. The active basis vectors are in the
specified inside eigenspace. Arbitrary reset amplitudes are allowed here. -/
def amp (r : Env P Q → ℂ) (b : Recv P Q) (e : Env P Q) (a : In P) : ℂ :=
  match b,a with
  | Sum.inl f, Sum.inl _ => if f=e then r e else 0
  | Sum.inr _, Sum.inr p => if e=Sum.inl p then 1 else 0
  | _,_ => 0

def localEnv (r : Env P Q → ℂ) (e f : Env P Q) (a a' : In P) : ℂ :=
  ∑ b : Recv P Q, amp r b e a * (starRingEnd ℂ) (amp r b f a')

theorem env_idle_idle (r : Env P Q → ℂ) (e f : Env P Q) (u v : Unit) :
    localEnv r e f (Sum.inl u) (Sum.inl v) =
      if e=f then r e * (starRingEnd ℂ) (r e) else 0 := by
  classical
  unfold localEnv
  rw [Fintype.sum_sum_type]
  by_cases h : e=f
  · subst f
    simp [amp,ite_mul,apply_ite (starRingEnd ℂ)]
  · simp [amp,h,Ne.symm h,ite_mul,apply_ite (starRingEnd ℂ)]

theorem env_active_active (r : Env P Q → ℂ) (e f : Env P Q) (u v : P) :
    localEnv r e f (Sum.inr u) (Sum.inr v) =
      if e=Sum.inl u ∧ f=Sum.inl v then 1 else 0 := by
  classical
  simp [localEnv, amp,Fintype.sum_sum_type,apply_ite (starRingEnd ℂ)]
  split <;> simp_all

@[simp] theorem env_idle_active (r : Env P Q → ℂ) (e f : Env P Q) (u : Unit) (v : P) :
    localEnv r e f (Sum.inl u) (Sum.inr v) = 0 := by
  simp [localEnv,amp,Fintype.sum_sum_type]

@[simp] theorem env_active_idle (r : Env P Q → ℂ) (e f : Env P Q) (u : P) (v : Unit) :
    localEnv r e f (Sum.inr u) (Sum.inl v) = 0 := by
  simp [localEnv,amp,Fintype.sum_sum_type]

def outside {P Q : Type*} : Env P Q → Bool
  | Sum.inl _ => false
  | Sum.inr _ => true

def active {P : Type*} : In P → Bool
  | Sum.inl _ => false
  | Sum.inr _ => true

theorem env_cross_flag_zero (r : Env P Q → ℂ) (e f : Env P Q) (a a' : In P)
    (h : outside e ≠ outside f) : localEnv r e f a a' = 0 := by
  cases a with
  | inl u =>
    cases a' with
    | inl v =>
      rw [env_idle_idle]
      have he : e ≠ f := fun h' => h (congrArg outside h')
      simp [he]
    | inr v => exact env_idle_active _ _ _ _ _
  | inr u =>
    cases a' with
    | inl v => exact env_active_idle _ _ _ _ _
    | inr v =>
      rw [env_active_active]
      by_cases hh : e=Sum.inl u ∧ f=Sum.inl v
      · exfalso
        exact h (by rw [hh.1,hh.2]; rfl)
      · simp [hh]

theorem env_cross_activity_zero (r : Env P Q → ℂ) (e f : Env P Q) (a a' : In P)
    (h : active a ≠ active a') : localEnv r e f a a' = 0 := by
  cases a <;> cases a' <;> simp_all [active]

theorem env_outside_active_zero (r : Env P Q → ℂ) (e f : Env P Q) (a a' : In P)
    (h : outside e = true) (ha : active a = true) : localEnv r e f a a' = 0 := by
  cases e with
  | inl p => simp [outside] at h
  | inr q =>
    cases a with
    | inl a => simp [active] at ha
    | inr p =>
      cases a' with
      | inl v => exact env_active_idle _ _ _ _ _
      | inr v => simp [env_active_active]
end Site

section Tensor
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {P Q : I → Type*} [∀ i, Fintype (P i)] [∀ i, Fintype (Q i)]
variable [∀ i, DecidableEq (P i)] [∀ i, DecidableEq (Q i)]

abbrev Inputs (P : I → Type*) := (i : I) → In (P i)
abbrev Envs (P Q : I → Type*) := (i : I) → Env (P i) (Q i)
abbrev Recvs (P Q : I → Type*) := (i : I) → Recv (P i) (Q i)

def tensorAmp (r : ∀ i, Env (P i) (Q i) → ℂ)
    (b : Recvs P Q) (e : Envs P Q) (a : Inputs P) : ℂ :=
  ∏ i, amp (r i) (b i) (e i) (a i)

/-- Actual partial-trace coefficients of a product of the local Stinespring
maps; applies to arbitrary, not necessarily product, input matrices. -/
def tensorEnv (r : ∀ i, Env (P i) (Q i) → ℂ) (ρ : Matrix (Inputs P) (Inputs P) ℂ)
    (e f : Envs P Q) : ℂ :=
  ∑ b : Recvs P Q, ∑ a : Inputs P, ∑ a' : Inputs P,
    (tensorAmp r b e a * (starRingEnd ℂ) (tensorAmp r b f a')) * ρ a a'

def tensorV (r : ∀ i, Env (P i) (Q i) → ℂ) :
    Matrix (Recvs P Q × Envs P Q) (Inputs P) ℂ :=
  fun be a => tensorAmp r be.1 be.2 a

theorem tensorEnv_is_partial_trace (r : ∀ i, Env (P i) (Q i) → ℂ)
    (ρ : Matrix (Inputs P) (Inputs P) ℂ) (e f : Envs P Q) :
    tensorEnv r ρ e f =
      ∑ b : Recvs P Q, (tensorV r * ρ * (tensorV r)ᴴ) (b,e) (b,f) := by
  unfold tensorEnv
  apply Finset.sum_congr rfl
  intro b _
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,tensorV,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro a' _
  change _ * ((starRingEnd ℂ) _) * _ = _ * _ * ((starRingEnd ℂ) _)
  ring

theorem tensorEnv_factorization (r : ∀ i, Env (P i) (Q i) → ℂ)
    (ρ : Matrix (Inputs P) (Inputs P) ℂ) (e f : Envs P Q) :
    tensorEnv r ρ e f =
      ∑ a : Inputs P, ∑ a' : Inputs P,
        (∏ i, localEnv (r i) (e i) (f i) (a i) (a' i))*ρ a a' := by
  unfold tensorEnv
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a' _
  rw [← Finset.sum_mul]
  congr 1
  unfold tensorAmp localEnv
  simp_rw [map_prod,← Finset.prod_mul_distrib]
  rw [Fintype.prod_sum]

def flag (e : Envs P Q) : I → Bool := fun i => outside (e i)
def activity (a : Inputs P) : I → Bool := fun i => active (a i)

theorem tensorEnv_block_diagonal (r : ∀ i, Env (P i) (Q i) → ℂ)
    (ρ : Matrix (Inputs P) (Inputs P) ℂ) (e f : Envs P Q) (h : flag e ≠ flag f) :
    tensorEnv r ρ e f = 0 := by
  classical
  have hw : ∃ i, outside (e i) ≠ outside (f i) := by
    by_contra! hc
    exact h (funext hc)
  obtain ⟨i,hi⟩ := hw
  rw [tensorEnv_factorization]
  apply Finset.sum_eq_zero
  intro a _
  apply Finset.sum_eq_zero
  intro a' _
  rw [Finset.prod_eq_zero (Finset.mem_univ i) (env_cross_flag_zero _ _ _ _ _ hi),zero_mul]

def activityPinch (ρ : Matrix (Inputs P) (Inputs P) ℂ) :
    Matrix (Inputs P) (Inputs P) ℂ := fun a b =>
  if activity a = activity b then ρ a b else 0

theorem tensorEnv_activity_pinch (r : ∀ i, Env (P i) (Q i) → ℂ)
    (ρ : Matrix (Inputs P) (Inputs P) ℂ) (e f : Envs P Q) :
    tensorEnv r (activityPinch ρ) e f = tensorEnv r ρ e f := by
  classical
  rw [tensorEnv_factorization,tensorEnv_factorization]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro a' _
  by_cases h : activity a = activity a'
  · simp [activityPinch,h]
  · have hw : ∃ i, active (a i) ≠ active (a' i) := by
      by_contra! hc
      exact h (funext hc)
    obtain ⟨i,hi⟩ := hw
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (env_cross_activity_zero _ _ _ _ _ hi)]
    simp
end Tensor

#print axioms env_idle_idle
#print axioms env_active_active
#print axioms env_outside_active_zero
#print axioms tensorEnv_is_partial_trace
#print axioms tensorEnv_factorization
#print axioms tensorEnv_block_diagonal
#print axioms tensorEnv_activity_pinch
end PlatypusV2.PlanePhysicalFlags

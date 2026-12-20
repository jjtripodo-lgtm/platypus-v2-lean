module
public import PlatypusV2.PlanePhysicalFlags

@[expose] public section

open BigOperators
open scoped Matrix
namespace PlatypusV2.PlanePhysicalReceiver
open PlanePhysicalFlags

section Site
variable {P Q : Type*} [Fintype P] [Fintype Q] [DecidableEq P] [DecidableEq Q]

def localRecv (r : Env P Q → ℂ) (b c : Recv P Q) (a a' : In P) : ℂ :=
  ∑ e : Env P Q, amp r b e a * (starRingEnd ℂ) (amp r c e a')

def recvWeight (r : Env P Q → ℂ) (b : Recv P Q) (a : In P) : ℂ :=
  match b,a with
  | Sum.inl e,Sum.inl _ => r e * (starRingEnd ℂ) (r e)
  | Sum.inr _,Sum.inr _ => 1
  | _,_ => 0

theorem localRecv_block (r : Env P Q → ℂ) (b c : Recv P Q) (a a' : In P)
    (h : active a = active a') :
    localRecv r b c a a' = if b=c ∧ a=a' then recvWeight r b a else 0 := by
  cases a <;> cases a' <;> simp [active] at h
  case inl.inl u v =>
    cases u; cases v
    cases b <;> cases c
    case inl.inl e f =>
      by_cases he : e=f
      · subst f
        simp [localRecv,amp,recvWeight,ite_mul,apply_ite (starRingEnd ℂ)]
      · simp [localRecv,amp,ite_mul,apply_ite (starRingEnd ℂ),he]
    all_goals simp [localRecv,amp,recvWeight]
  case inr.inr u v =>
    cases b <;> cases c
    case inr.inr z w =>
      cases z; cases w
      by_cases hh : u=v
      · subst v
        simp [localRecv,amp,recvWeight,apply_ite (starRingEnd ℂ)]
      · simp [localRecv,amp,apply_ite (starRingEnd ℂ),hh,Ne.symm hh]
    all_goals simp [localRecv,amp,recvWeight]

theorem localRecv_diag_activity (r : Env P Q → ℂ) (b : Recv P Q) (a a' : In P)
    (h : active a ≠ active a') : localRecv r b b a a' = 0 := by
  cases a <;> cases a' <;> cases b <;> simp_all [localRecv,active,amp]
end Site

section Tensor
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {P Q : I → Type*} [∀ i, Fintype (P i)] [∀ i, Fintype (Q i)]
variable [∀ i, DecidableEq (P i)] [∀ i, DecidableEq (Q i)]

def tensorRecv (r : ∀ i, Env (P i) (Q i) → ℂ) (ρ : Matrix (Inputs P) (Inputs P) ℂ)
    (b c : Recvs P Q) : ℂ :=
  ∑ e : Envs P Q, (tensorV r * ρ * (tensorV r)ᴴ) (b,e) (c,e)

theorem tensorRecv_factorization (r : ∀ i, Env (P i) (Q i) → ℂ)
    (ρ : Matrix (Inputs P) (Inputs P) ℂ) (b c : Recvs P Q) :
    tensorRecv r ρ b c =
      ∑ a : Inputs P, ∑ a' : Inputs P,
        (∏ i, localRecv (r i) (b i) (c i) (a i) (a' i))*ρ a a' := by
  unfold tensorRecv
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,tensorV,Finset.sum_mul]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a' _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  simp_rw [mul_right_comm (tensorAmp r _ _ _) (ρ _ _) (star (tensorAmp r _ _ _)), ← starRingEnd_apply]
  rw [← Finset.sum_mul]
  congr 1
  unfold tensorAmp localRecv
  simp_rw [map_prod,← Finset.prod_mul_distrib]
  rw [Fintype.prod_sum]

theorem tensorRecv_pinch_diagonal_preserved (r : ∀ i, Env (P i) (Q i) → ℂ)
    (ρ : Matrix (Inputs P) (Inputs P) ℂ) (b : Recvs P Q) :
    tensorRecv r (activityPinch ρ) b b = tensorRecv r ρ b b := by
  classical
  rw [tensorRecv_factorization,tensorRecv_factorization]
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
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (localRecv_diag_activity _ _ _ _ hi)]
    simp

theorem tensorRecv_pinch_exact (r : ∀ i, Env (P i) (Q i) → ℂ)
    (ρ : Matrix (Inputs P) (Inputs P) ℂ) (b c : Recvs P Q) :
    tensorRecv r (activityPinch ρ) b c = if b=c then
      ∑ a : Inputs P, (∏ i, recvWeight (r i) (b i) (a i))*ρ a a else 0 := by
  classical
  rw [tensorRecv_factorization]
  have hterm (a a' : Inputs P) : (∏ i, localRecv (r i) (b i) (c i) (a i) (a' i)) *
      activityPinch ρ a a' = if b=c ∧ a=a' then
        (∏ i, recvWeight (r i) (b i) (a i))*ρ a a else 0 := by
    by_cases h : activity a = activity a'
    · by_cases hh : b=c ∧ a=a'
      · obtain ⟨rfl,rfl⟩ := hh
        simp [activityPinch,localRecv_block]
      · have hw : ∃ i, ¬(b i=c i ∧ a i=a' i) := by
          by_contra! hall
          exact hh ⟨funext (fun i => (hall i).1),funext (fun i => (hall i).2)⟩
        obtain ⟨i,hi⟩ := hw
        have ha := congrFun h i
        rw [Finset.prod_eq_zero (Finset.mem_univ i)
          (by rw [localRecv_block _ _ _ _ _ ha]; simp [hi])]
        simp [hh]
    · have hd : ¬(b=c ∧ a=a') := fun hv => h (congrArg activity hv.2)
      simp [activityPinch,h,hd]
  simp_rw [hterm]
  by_cases h : b=c <;> simp [h]

#print axioms localRecv_block
#print axioms tensorRecv_factorization
#print axioms tensorRecv_pinch_diagonal_preserved
#print axioms tensorRecv_pinch_exact
end Tensor
end PlatypusV2.PlanePhysicalReceiver

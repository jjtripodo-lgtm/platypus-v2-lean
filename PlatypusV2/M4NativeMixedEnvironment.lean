module
public import PlatypusV2.M4NativeMixedPinch
public import PlatypusV2.PlaneSectorRecovery

@[expose] public section

namespace PlatypusV2.M4NativeMixedPinch
open Finset Matrix PlanePhysicalFlags PlaneSectorDensity PlaneSectorRecovery
open scoped BigOperators
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

abbrev OutMixed (ι : Type*) := (i : Option ι) → Site i

def inEnv (e : OutMixed ι) : Envs (Site (ι := ι)) (fun _ => Empty) := fun i => Sum.inl (e i)

def activeRestrict (z : Option ι → Bool) (e : OutMixed ι) : SectorIndex Site z :=
  fun i => e i.1

noncomputable def idleWeight (p : ι → ℝ) (z : Option ι → Bool) (e f : OutMixed ι) : ℂ :=
  ∏ i, if z i then 1 else if e i = f i then (siteProb p i (e i) : ℂ) else 0

omit [Fintype ι] [DecidableEq ι] in
theorem localEnv_native (p : ι → ℝ) (hp : ∀ j, p j ∈ Set.Icc (0:ℝ) 1) (i : Option ι)
    (e f : Site i) (a a' : In (Site i)) :
    localEnv (reset p i) (Sum.inl e) (Sum.inl f) a a' =
      match a,a' with
      | .inl _,.inl _ => if e=f then (siteProb p i e : ℂ) else 0
      | .inr x,.inr y => if e=x ∧ f=y then 1 else 0
      | _,_ => 0 := by
  cases a with
  | inl u =>
    cases a' with
    | inl v =>
      rw [env_idle_idle]
      by_cases h : e=f
      · subst f
        simp only [ite_true]
        rw [Complex.mul_conj]
        exact congrArg Complex.ofReal (resetProb_eq p hp i e)
      · simp [h]
    | inr y => simp
  | inr x =>
    cases a' with
    | inl v => simp
    | inr y => simpa only [Sum.inl.injEq] using
      (env_active_active (reset p i) (Sum.inl e) (Sum.inl f) x y)

omit [DecidableEq ι] in
theorem native_sector_coefficient (p : ι → ℝ) (hp : ∀ j, p j ∈ Set.Icc (0:ℝ) 1)
    (z : Option ι → Bool) (e f : OutMixed ι) (x y : SectorIndex Site z) :
    (∏ i, localEnv (reset p i) (inEnv e i) (inEnv f i) (encode z x i) (encode z y i)) =
      if activeRestrict z e = x ∧ activeRestrict z f = y then idleWeight p z e f else 0 := by
  by_cases h : activeRestrict z e = x ∧ activeRestrict z f = y
  · rw [ite_eq_left h]
    unfold idleWeight
    apply prod_congr rfl
    intro i _
    by_cases hi : z i = true
    · have hx := congrFun h.1 ⟨i,hi⟩
      have hy := congrFun h.2 ⟨i,hi⟩
      simpa [inEnv,encode,hi,localEnv_native p hp,activeRestrict] using
        (show (if e i = x ⟨i,hi⟩ ∧ f i = y ⟨i,hi⟩ then (1:ℂ) else 0)=1 by
          rw [ite_eq_left ⟨hx,hy⟩])
    · simp [inEnv,encode,hi,localEnv_native p hp]
  · rw [ite_eq_right h]
    rcases not_and_or.mp h with hx|hy
    · obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
      apply prod_eq_zero (mem_univ i.1)
      simp [inEnv,encode,i.2,localEnv_native p hp,show e i.1 ≠ x i from hi]
    · obtain ⟨i,hi⟩ := Function.ne_iff.mp hy
      apply prod_eq_zero (mem_univ i.1)
      simp [inEnv,encode,i.2,localEnv_native p hp,show f i.1 ≠ y i from hi]

theorem native_environment_entry (p : ι → ℝ) (hp : ∀ j, p j ∈ Set.Icc (0:ℝ) 1)
    (ρ : Matrix (InMixed ι) (InMixed ι) ℂ) (e f : OutMixed ι) :
    tensorEnv (reset p) ρ (inEnv e) (inEnv f) =
      ∑ z : Option ι → Bool, idleWeight p z e f *
        restricted z ρ (activeRestrict z e) (activeRestrict z f) := by
  rw [← tensorEnv_activity_pinch, tensorEnv_factorization]
  simp only [activityPinch, mul_ite, mul_zero]
  calc
    _ = ∑ z : Option ι → Bool, ∑ a : InMixed ι, ∑ b : InMixed ι,
      if activity a = z then if activity b = z then
      (∏ i, localEnv (reset p i) (inEnv e i) (inEnv f i) (a i) (b i))*ρ a b else 0 else 0 := by
      conv_rhs => rw [Finset.sum_comm]
      apply sum_congr rfl
      intro a _
      conv_rhs => rw [Finset.sum_comm]
      apply sum_congr rfl
      intro b _
      symm
      rw [Finset.sum_eq_single (activity a)]
      · simp [eq_comm]
      · intro z _ hz
        simp [Ne.symm hz]
      · simp
    _ = _ := by
      apply sum_congr rfl
      intro z _
      have hh (a : InMixed ι) :
          (∑ b : InMixed ι, if activity a=z then if activity b=z then
          (∏ i, localEnv (reset p i) (inEnv e i) (inEnv f i) (a i) (b i))*ρ a b else 0 else 0) =
          if activity a=z then ∑ b : InMixed ι, if activity b=z then
          (∏ i, localEnv (reset p i) (inEnv e i) (inEnv f i) (a i) (b i))*ρ a b else 0 else 0 := by
        by_cases ha : activity a=z <;> simp [ha]
      simp_rw [hh,sum_active_sector, native_sector_coefficient p hp z e f]
      simp only [ite_mul,zero_mul]
      rw [Finset.sum_eq_single (activeRestrict z e)]
      · simp only [true_and]
        rw [Finset.sum_eq_single (activeRestrict z f)]
        · simp only [eq_self,ite_true,restricted,Matrix.submatrix_apply]
        · intro y _ hy
          rw [ite_eq_right (Ne.symm hy)]
        · simp
      · intro x _ hx
        apply Finset.sum_eq_zero
        intro y _
        rw [ite_eq_right (fun h => hx h.1.symm)]
      · simp

#print axioms native_environment_entry
end PlatypusV2.M4NativeMixedPinch

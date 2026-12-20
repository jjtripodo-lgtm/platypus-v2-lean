module
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith

@[expose] public section

open BigOperators
namespace PlatypusV2.PlaneFlagMass

variable {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K]

noncomputable def localWeight (tau : ℝ) (active inside : Bool) : ℝ :=
  if active then (if inside then 1 else 0) else (if inside then tau else 1-tau)

noncomputable def kernel (lam : I → ℝ) (active : I → Bool) (y : I → Bool) : ℝ :=
  ∏ i, localWeight (lam i) (active i) (y i)

theorem local_normalizes (tau : ℝ) (a : Bool) : (∑ b : Bool, localWeight tau a b) = 1 := by
  cases a <;> simp [localWeight]

theorem kernel_normalizes (lam : I → ℝ) (active : I → Bool) :
    (∑ y : I → Bool, kernel lam active y) = 1 := by
  unfold kernel
  rw [← Fintype.prod_sum]
  simp_rw [local_normalizes]
  simp

theorem kernel_inside_marginal (lam : I → ℝ) (active : I → Bool) (i : I) :
    (∑ y : I → Bool, if y i then kernel lam active y else 0) =
      localWeight (lam i) (active i) true := by
  classical
  let g : I → Bool → ℝ := fun j b =>
    if j=i ∧ b=false then 0 else localWeight (lam j) (active j) b
  have hg (y : I → Bool) :
      (if y i then kernel lam active y else 0) = ∏ j, g j (y j) := by
    cases h : y i with
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      symm
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp [g,h]
    | true =>
      simp only [ite_true]
      unfold kernel
      apply Finset.prod_congr rfl
      intro j _
      by_cases hj : j=i
      · subst j; simp [g,h]
      · simp [g,hj]
  simp_rw [hg]
  rw [← Fintype.prod_sum]
  rw [Finset.prod_eq_single i]
  · simp [g]
  · intro j _ hj
    simpa [g,hj] using local_normalizes (lam j) (active j)
  · simp

noncomputable def joint (m : K → ℝ) (lam : I → ℝ) (active : K → I → Bool)
    (a : K) (y : I → Bool) : ℝ := m a * kernel lam (active a) y

noncomputable def inactive (m : K → ℝ) (active : K → I → Bool) (i : I) : ℝ :=
  ∑ a, if active a i then 0 else m a

theorem joint_inactive_inside (m : K → ℝ) (lam : I → ℝ) (active : K → I → Bool) (i : I) :
    (∑ a, ∑ y : I → Bool, if y i && !(active a i) then joint m lam active a y else 0) =
      lam i * inactive m active i := by
  unfold inactive
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  cases h : active a i with
  | false =>
    simp only [Bool.not_false, Bool.and_true, Bool.false_eq_true, ite_false, joint]
    rw [show (∑ y : I → Bool, if y i then m a * kernel lam (active a) y else 0) =
        m a * ∑ y : I → Bool, if y i then kernel lam (active a) y else 0 by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro y _; split <;> simp]
    rw [kernel_inside_marginal]
    simp [localWeight,h,mul_comm]
  | true => simp

theorem joint_inside (m : K → ℝ) (hm : ∑ a, m a = 1)
    (lam : I → ℝ) (active : K → I → Bool) (i : I) :
    (∑ a, ∑ y : I → Bool, if y i then joint m lam active a y else 0) =
      1-(1-lam i)*inactive m active i := by
  unfold inactive
  rw [Finset.mul_sum]
  nth_rw 1 [← hm]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro a _
  rw [show (∑ y : I → Bool, if y i then joint m lam active a y else 0) =
      m a * ∑ y : I → Bool, if y i then kernel lam (active a) y else 0 by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro y _; split <;> simp [joint]]
  rw [kernel_inside_marginal]
  cases h : active a i <;> simp [localWeight] ; ring

#print axioms kernel_normalizes
#print axioms kernel_inside_marginal
#print axioms joint_inactive_inside
#print axioms joint_inside
end PlatypusV2.PlaneFlagMass

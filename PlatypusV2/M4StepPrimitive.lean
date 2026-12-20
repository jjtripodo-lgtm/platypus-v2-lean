module
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Topology.Order.OrderClosed

@[expose] public section
namespace PlatypusV2.M4SlackClock
open Filter Finset Set
open scoped Topology
variable {ι : Type*} [Fintype ι]

noncomputable def hinge (a t : ℝ) : ℝ := max 0 (t-a)

theorem hinge_deriv {a t : ℝ} (h : t ≠ a) :
    HasDerivAt (hinge a) (if a < t then 1 else 0) t := by
  by_cases ht : a < t
  · rw [ite_eq_left ht]
    apply ((hasDerivAt_id t).sub_const a).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds ht] with u (hu : a < u)
    exact (max_eq_right (sub_nonneg.mpr (le_of_lt hu)))
  · rw [ite_eq_right ht]
    have hh : t < a := lt_of_le_of_ne (le_of_not_gt ht) h
    apply (hasDerivAt_const t 0).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds hh] with u (hu : u < a)
    exact (max_eq_left (sub_nonpos.mpr (le_of_lt hu)))

noncomputable def stepPrimitive (u v c : ι → ℝ) (t : ℝ) :=
  ∑ i, c i*(hinge (u i) t-hinge (v i) t)

noncomputable def stepRate (u v c : ι → ℝ) (t : ℝ) :=
  ∑ i, c i*((if u i < t then 1 else 0)-(if v i < t then 1 else 0))

theorem stepPrimitive_continuous (u v c : ι → ℝ) :
    Continuous (stepPrimitive u v c) := by
  have ch (a : ℝ) : Continuous (hinge a) := by
    unfold hinge
    exact (continuous_const : Continuous (fun _ : ℝ => (0:ℝ))).max
      (continuous_id.sub (continuous_const : Continuous (fun _ : ℝ => a)))
  exact continuous_finsetSum _ fun i _ => continuous_const.mul ((ch (u i)).sub (ch (v i)))

theorem stepPrimitive_derivative (u v c : ι → ℝ) {t : ℝ}
    (htu : ∀ i, t ≠ u i) (htv : ∀ i, t ≠ v i) :
    HasDerivAt (stepPrimitive u v c) (stepRate u v c t) t := by
  exact HasDerivAt.fun_sum fun i _ => ((hinge_deriv (htu i)).sub (hinge_deriv (htv i))).const_mul (c i)

theorem stepPrimitive_endpoints (u v c : ι → ℝ) (hu : ∀ i, 0 ≤ u i)
    (huv : ∀ i, u i ≤ v i) (hv : ∀ i, v i ≤ 1) :
    stepPrimitive u v c 0 = 0 ∧
    stepPrimitive u v c 1 = ∑ i, c i*(v i-u i) := by
  constructor
  · unfold stepPrimitive
    apply sum_eq_zero
    intro i _
    rw [hinge,hinge,max_eq_left (sub_nonpos.mpr (hu i)),
      max_eq_left (sub_nonpos.mpr ((hu i).trans (huv i))), sub_self, mul_zero]
  · unfold stepPrimitive
    apply sum_congr rfl
    intro i _
    rw [hinge,hinge,max_eq_right (sub_nonneg.mpr ((huv i).trans (hv i))),
      max_eq_right (sub_nonneg.mpr (hv i))]
    ring

theorem stepRate_nonnegative (u v c : ι → ℝ)
    (huv : ∀ i, u i ≤ v i) (hc : ∀ i, 0 ≤ c i) (t : ℝ) :
    0 ≤ stepRate u v c t := by
  apply sum_nonneg
  intro i _
  apply mul_nonneg (hc i)
  by_cases h : v i < t
  · rw [ite_eq_left h,ite_eq_left ((huv i).trans_lt h),sub_self]
  · rw [ite_eq_right h,sub_zero]
    split_ifs <;> norm_num

theorem stepPrimitive_limit (u v c : ι → ℝ) (hu : ∀ i, 0 ≤ u i)
    (huv : ∀ i, u i ≤ v i) (hv : ∀ i, v i ≤ 1) :
    Tendsto (stepPrimitive u v c) (𝓝[>] (0:ℝ)) (𝓝 0) ∧
    Tendsto (stepPrimitive u v c) (𝓝[<] (1:ℝ)) (𝓝 (∑ i, c i*(v i-u i))) := by
  have hc := stepPrimitive_continuous u v c
  have he := stepPrimitive_endpoints u v c hu huv hv
  have h0 := hc.continuousAt (x := (0:ℝ)).continuousWithinAt (s := Ioi 0)
  have h1 := hc.continuousAt (x := (1:ℝ)).continuousWithinAt (s := Iio 1)
  change Tendsto _ _ (𝓝 (stepPrimitive u v c 0)) at h0
  change Tendsto _ _ (𝓝 (stepPrimitive u v c 1)) at h1
  rw [he.1] at h0
  rw [he.2] at h1
  exact ⟨h0,h1⟩

#print axioms stepPrimitive_limit
#print axioms stepPrimitive_derivative
#print axioms stepPrimitive_endpoints
end PlatypusV2.M4SlackClock

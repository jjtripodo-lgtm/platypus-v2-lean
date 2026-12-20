module
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

@[expose] public section

namespace PlatypusV2.TriangleSpectralJensen
open scoped BigOperators

theorem bistochastic_negMulLog {X : Type*} [Fintype X]
    (q : X → X → ℝ) (x : X → ℝ)
    (hq : ∀ i j, 0 ≤ q i j) (hr : ∀ i, ∑ j, q i j = 1)
    (hc : ∀ j, ∑ i, q i j = 1) (hx : ∀ i, 0 ≤ x i) :
    (∑ j, Real.negMulLog (x j)) ≤
      ∑ i, Real.negMulLog (∑ j, q i j * x j) := by
  calc
    _ = ∑ i, ∑ j, q i j * Real.negMulLog (x j) := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_mul, hc, one_mul]
    _ ≤ _ := Finset.sum_le_sum fun i _ => by
      simpa only [smul_eq_mul] using Real.concaveOn_negMulLog.le_map_sum
        (t := Finset.univ) (w := q i) (p := x)
        (fun j _ => hq i j) (hr i) (fun j _ => hx j)

theorem double_jensen {E X : Type*} [Fintype E] [Fintype X]
    (w : E → ℝ) (q : E → X → X → ℝ) (x : E → X → ℝ)
    (hw : ∀ k, 0 ≤ w k) (hs : ∑ k, w k = 1)
    (hq : ∀ k i j, 0 ≤ q k i j) (hr : ∀ k i, ∑ j, q k i j = 1)
    (hc : ∀ k j, ∑ i, q k i j = 1) (hx : ∀ k i, 0 ≤ x k i) :
    (∑ k, w k * ∑ j, Real.negMulLog (x k j)) ≤
      ∑ i, Real.negMulLog (∑ k, w k * ∑ j, q k i j * x k j) := by
  calc
    _ ≤ ∑ k, w k * ∑ i, Real.negMulLog (∑ j, q k i j * x k j) :=
      Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
        (bistochastic_negMulLog (q k) (x k) (hq k) (hr k) (hc k) (hx k)) (hw k)
    _ = ∑ i, ∑ k, w k * Real.negMulLog (∑ j, q k i j * x k j) := by
      simp_rw [Finset.mul_sum]
      exact Finset.sum_comm
    _ ≤ _ := Finset.sum_le_sum fun i _ => by
      simpa only [smul_eq_mul] using Real.concaveOn_negMulLog.le_map_sum
        (t := Finset.univ) (w := w) (p := fun k => ∑ j, q k i j * x k j)
        (fun k _ => hw k) hs
        (fun k _ => Finset.sum_nonneg fun j _ => mul_nonneg (hq k i j) (hx k j))

#print axioms bistochastic_negMulLog
#print axioms double_jensen
end PlatypusV2.TriangleSpectralJensen

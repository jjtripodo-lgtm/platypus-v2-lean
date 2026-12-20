module

public import PlatypusV2.M4NativeEarlyTransport
public import PlatypusV2.M4PayoffStrips
public import PlatypusV2.M4ActualGridRealIdentity

@[expose] public section

/-! Pure analytic all-z assembly of the original early cells. It accepts
a whole-cell boundary bound and one fixed earlier pivot tail. Numerical
proofs of those two inequalities belong to the interval provider. -/
namespace PlatypusV2.M4NativeEarlyRow
open Set M4CutoffShape

theorem original_early_row (R t₀ t x B : ℝ)
    (hR : 1 < R) (hroot : R^3=R^2+1)
    (ht₀ : 0 ≤ t₀) (ht₀t : t₀ ≤ t) (ht : t ≤ 42/256)
    (hx : 0 ≤ x) (hB : 0 ≤ B)
    (hz : M4Cutoff.payoff (1-t) (Real.log R/(1-t)) 0 ≤ B)
    (hPivot : ∀ y, Real.log R/(1-t₀) ≤ y →
      M4Cutoff.payoff (1-t₀) (Real.log R/(1-t₀)) y ≤ B) :
    M4Cutoff.payoff (1-t) (Real.log R/(1-t)) x ≤ B := by
  have ht0 : 0 ≤ t := ht₀.trans ht₀t
  have hr : 0 < 1-t := sub_pos.mpr (ht.trans_lt (by norm_num))
  have hw := div_pos (Real.log_pos hR) hr
  by_cases hxw : x ≤ Real.log R/(1-t)
  · exact (payoff_left_endpoint_max _ _ _ hw hr (by linarith) hx hxw).trans
      (max_le hz hB)
  · exact M4NativeEarlyTransport.early_right_transport R t₀ t B hR hroot
      ht₀ ht₀t ht hPivot (le_of_not_ge hxw)

theorem native_early_row (R t₀ t x B : ℝ)
    (hR : 1 < R) (hroot : R^3=R^2+1)
    (ht₀ : 0 ≤ t₀) (ht₀t : t₀ ≤ t) (ht : t ≤ 42/256)
    (hx : 0 ≤ x) (hB : 0 ≤ B)
    (hz : M4ActualGrid.F.real t 0 (Real.log R) ≤ B)
    (hPivot : ∀ y, Real.log R/(1-t₀) ≤ y →
      M4ActualGrid.F.real t₀ y (Real.log R) ≤ B) :
    M4ActualGrid.F.real t x (Real.log R) ≤ B := by
  have ht1 : t < 1 := ht.trans_lt (by norm_num)
  have h₀1 := ht₀t.trans_lt ht1
  have hw := div_pos (Real.log_pos hR) (sub_pos.mpr ht1)
  have hwp := div_pos (Real.log_pos hR) (sub_pos.mpr h₀1)
  rw [M4ActualGrid.F_real_eq _ _ _ hw] at hz ⊢
  refine original_early_row R t₀ t x B hR hroot ht₀ ht₀t ht hx hB hz ?_
  intro y hy
  have H := hPivot y hy
  rw [M4ActualGrid.F_real_eq _ _ _ hwp] at H
  exact H

#print axioms original_early_row
#print axioms native_early_row
end PlatypusV2.M4NativeEarlyRow

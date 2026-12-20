module

public import PlatypusV2.M4NativeEarlyRow

@[expose] public section

/-! The original 42 early cells and 15 reusable right pivot slots.
This module states exactly which real inequalities a numerical table
must supply; it does not assert that any finite stage has been evaluated. -/
namespace PlatypusV2.M4NativeEarlyTable
open Set

noncomputable def left (j : Fin 42) : ℝ := (j.val:ℝ)/256
noncomputable def right (j : Fin 42) : ℝ := ((j.val:ℝ)+1)/256
noncomputable def atPivot (p : Fin 15) : ℝ := (p.val:ℝ)/256
def pivot (j : Fin 42) : Fin 15 := ⟨min j.val 14,(min_le_right _ _).trans_lt (by decide)⟩

theorem pivot_left (j : Fin 42) : atPivot (pivot j) ≤ left j := by
  have h : ((pivot j).val:ℝ) ≤ (j.val:ℝ) := by
    exact_mod_cast (show (pivot j).val ≤ j.val from min_le_left _ _)
  exact div_le_div_of_nonneg_right h (by norm_num)

theorem row_right (j : Fin 42) : right j ≤ (42/256:ℝ) := by
  have h : (j.val:ℝ) ≤ 41 := by exact_mod_cast (Nat.le_of_lt_succ j.isLt)
  unfold right
  linarith

theorem initial_time : left (⟨0,by decide⟩ : Fin 42) = 0 := by
  norm_num [left]

theorem transition_seam : right (⟨41,by decide⟩ : Fin 42) = (42/256:ℝ) := by
  norm_num [right]

theorem pivot_reused (j : Fin 42) (hj : 14 ≤ j.val) : (pivot j).val = 14 :=
  min_eq_right hj

/-- Exact numerical interfaces, with no implicit table lookup or hidden
selection over t. A right pivot carries a bound for its entire right
half at that fixed time before the early transport theorem is used. -/
structure PointInputs (R : ℝ) where
  boundaryCap : Fin 42 → ℝ
  pivotCap : Fin 15 → ℝ
  boundary : ∀ j t, t ∈ Icc (left j) (right j) →
    M4ActualGrid.F.real t 0 (Real.log R) ≤ boundaryCap j
  rightPivot : ∀ p x, Real.log R/(1-atPivot p) ≤ x →
    M4ActualGrid.F.real (atPivot p) x (Real.log R) ≤ pivotCap p

noncomputable def PointInputs.cap {R : ℝ} (P : PointInputs R) (j : Fin 42) : ℝ :=
  max 0 (max (P.boundaryCap j) (P.pivotCap (pivot j)))

theorem PointInputs.cap_nonneg {R : ℝ} (P : PointInputs R) (j : Fin 42) :
    0 ≤ P.cap j := le_max_left _ _

theorem PointInputs.native_row {R : ℝ} (P : PointInputs R)
    (hR : 1 < R) (hroot : R^3=R^2+1)
    (j : Fin 42) (t x : ℝ) (ht : t ∈ Icc (left j) (right j)) (hx : 0 ≤ x) :
    M4ActualGrid.F.real t x (Real.log R) ≤ P.cap j := by
  have ht₀ : 0 ≤ atPivot (pivot j) := by unfold atPivot; positivity
  refine M4NativeEarlyRow.native_early_row R (atPivot (pivot j)) t x (P.cap j)
    hR hroot ht₀ ((pivot_left j).trans ht.1) (ht.2.trans (row_right j))
    hx (P.cap_nonneg j) ?_ ?_
  · exact (P.boundary j t ht).trans ((le_max_left _ _).trans (le_max_right _ _))
  · intro y hy
    exact (P.rightPivot (pivot j) y hy).trans ((le_max_right _ _).trans (le_max_right _ _))

#print axioms pivot_left
#print axioms transition_seam
#print axioms PointInputs.native_row
end PlatypusV2.M4NativeEarlyTable

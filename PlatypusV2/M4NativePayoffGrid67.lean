module

public import PlatypusV2.M4EarlyGridComplete
public import PlatypusV2.M4Row42Native
public import PlatypusV2.M4LateLiteralVerified
public import Lean.Elab.Tactic.Omega

@[expose] public section

/-! The original finite payoff grid, with the exact rational row caps
from the component providers. This module does not mention the integral,
coherent information, or a physical interpolation clock. -/
namespace PlatypusV2.M4NativePayoffGrid67
open Set

noncomputable def left (j : Fin 67) : ℝ := (j.val:ℝ)/256
noncomputable def right (j : Fin 67) : ℝ := ((j.val:ℝ)+1)/256

def earlyIndex (j : Fin 67) (h : j.val < 42) : Fin 42 := ⟨j.val,h⟩
def lateIndex (j : Fin 67) (h : 43 ≤ j.val) : Fin 24 :=
  ⟨j.val-43, by have hj := j.isLt; omega⟩

def lateCapQ (p : Fin 24) : ℚ := max 0 (M4LateLiteralData.exactUpper p)

def capQ (j : Fin 67) : ℚ :=
  if h : j.val < 42 then M4EarlyGridComplete.capQ (earlyIndex j h)
  else if hm : j.val = 42 then M4Row42LiteralData.cap
  else lateCapQ (lateIndex j (by omega))

theorem capQ_nonneg (j : Fin 67) : 0 ≤ capQ j := by
  unfold capQ
  split
  · exact M4EarlyGridComplete.capQ_nonneg _
  · split
    · exact M4Row42LiteralData.cap_nonneg
    · exact le_max_left _ _

theorem lateCap_cast (p : Fin 24) : M4LateLiteralSound.cap p = (lateCapQ p:ℝ) := by
  unfold M4LateLiteralSound.cap lateCapQ
  push_cast
  rfl

private theorem lateVal (j : Fin 67) (hj : 43 ≤ j.val) :
    ((lateIndex j hj).val:ℝ) + 43 = (j.val:ℝ) := by
  have hn : (lateIndex j hj).val + 43 = j.val := Nat.sub_add_cancel hj
  exact_mod_cast hn

theorem closed_row (R : ℝ) (hR : 1 < R) (hpoly : R^3 = R^2+1)
    (j : Fin 67) (t x : ℝ) (ht : t ∈ Icc (left j) (right j)) (hx : 0 ≤ x) :
    M4ActualGrid.F.real t x (Real.log R) ≤ (capQ j:ℝ) := by
  by_cases he : j.val < 42
  · rw [capQ,dite_eq_left he]
    apply M4EarlyGridComplete.native_early_rows R hR hpoly (earlyIndex j he) t x _ hx
    simpa [left,right,earlyIndex,M4NativeEarlyTable.left,M4NativeEarlyTable.right] using ht
  · rw [capQ,dite_eq_right he]
    by_cases hm : j.val = 42
    · rw [dite_eq_left hm]
      have htime : t ∈ Icc (42/256:ℝ) (43/256) := by
        norm_num [left,right,hm] at ht
        constructor <;> linarith only [ht.1,ht.2]
      have hrow := M4Row42Native.native_row42 R t x hR hpoly htime hx
      norm_num [M4Row42LiteralData.cap] at hrow ⊢
      exact hrow
    · rw [dite_eq_right hm]
      have hl : 43 ≤ j.val := by omega
      let p := lateIndex j hl
      have hidx : (p.val:ℝ)+43 = (j.val:ℝ) := lateVal j hl
      have hleft : M4NativeLateBlock.left p = left j := by
        unfold M4NativeLateBlock.left left
        rw [hidx]
      have hright : M4NativeLateBlock.right p = right j := by
        unfold M4NativeLateBlock.right right
        rw [show (p.val:ℝ)+44 = (j.val:ℝ)+1 by linarith only [hidx]]
      have htime : t ∈ Icc (M4NativeLateBlock.left p) (M4NativeLateBlock.right p) := by
        rwa [hleft,hright]
      have hrow :=
        (M4LateLiteralVerified.checked_late_grid_and_zero R hR hpoly).row p t htime x hx
      rw [lateCap_cast] at hrow
      exact hrow

theorem zero_tail (R : ℝ) (hR : 1 < R) (hpoly : R^3 = R^2+1)
    (t x : ℝ) (ht : t ∈ Ico (67/256:ℝ) 1) (hx : 0 ≤ x) :
    M4ActualGrid.F.real t x (Real.log R) ≤ 0 :=
  (M4LateLiteralVerified.checked_late_grid_and_zero R hR hpoly).zero t ht x hx

structure CheckedPayoffGrid (R : ℝ) : Prop where
  nonneg : ∀ j, 0 ≤ (capQ j:ℝ)
  row : ∀ j t x, t ∈ Icc (left j) (right j) → 0 ≤ x →
    M4ActualGrid.F.real t x (Real.log R) ≤ (capQ j:ℝ)
  zero : ∀ t x, t ∈ Ico (67/256:ℝ) 1 → 0 ≤ x →
    M4ActualGrid.F.real t x (Real.log R) ≤ 0

theorem checked_grid (R : ℝ) (hR : 1 < R) (hpoly : R^3 = R^2+1) :
    CheckedPayoffGrid R where
  nonneg j := by exact_mod_cast capQ_nonneg j
  row := closed_row R hR hpoly
  zero := zero_tail R hR hpoly

#print axioms closed_row
#print axioms zero_tail
#print axioms checked_grid
end PlatypusV2.M4NativePayoffGrid67

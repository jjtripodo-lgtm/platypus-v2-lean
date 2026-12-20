module

public import PlatypusV2.M4EarlyBoundaryLiteralReceipt
public import PlatypusV2.M4RationalEvaluatorSound
public import PlatypusV2.M4ActualGridFtIdentity
public import PlatypusV2.M4MidpointBound
public import PlatypusV2.M4PlasticGroundStandalone
public import PlatypusV2.M4NativeEarlyTable

@[expose] public section

/-! Exact point-to-time-row semantics for the 42 early x=0 packets.
The 15 pivot certificates are a separate input, not re-evaluated here. -/
namespace PlatypusV2.M4EarlyBoundarySound
open Set M4ActualGrid M4RationalInterpreter M4NativeEarlyTable
open M4CompactCertificate M4EarlyBoundaryLiterals

private theorem box_abs {b : Box} {x : ℝ} (h : b.Mem x) :
    |x| ≤ (absMax b : ℝ) := by
  unfold absMax
  push_cast
  apply abs_le.mpr
  exact ⟨(neg_le_neg (le_max_left |(b.lo:ℝ)| |(b.hi:ℝ)|)).trans
    ((by simpa using neg_le_neg (le_abs_self (-(b.lo:ℝ))) :
      -|(b.lo:ℝ)| ≤ (b.lo:ℝ)).trans h.1),
    h.2.trans ((le_abs_self _).trans (le_max_right _ _))⟩

private theorem midpoint_mem (j : Fin 42) :
    (tMiddle j).Mem ((left j+right j)/2) := by
  have h : ((((2*j.val+1:ℕ):ℚ)/512:ℚ):ℝ) = (left j+right j)/2 := by
    push_cast
    unfold left right
    ring
  exact ⟨h.le,h.ge⟩

private theorem whole_mem (j : Fin 42) {u : ℝ} (hu : u ∈ Icc (left j) (right j)) :
    (tWhole j).Mem u := by
  simpa [tWhole,Box.Mem,left,right,Nat.cast_add] using hu

theorem boundary_real (j : Fin 42) (R t : ℝ) (hR : 1 < R) (hroot : R^3=R^2+1)
    (ht : t ∈ Icc (left j) (right j)) :
    F.real t 0 (Real.log R) ≤ (cap j:ℝ) := by
  let a := Real.log R
  have ha : 0 < a := Real.log_pos hR
  have hA : rootBox.Mem a := by
    have h := M4PlasticGroundStandalone.plastic_ground R hR hroot
    norm_num [a,rootBox,Box.Mem] at h ⊢
    exact h
  have hY : zeroBox.Mem (0:ℝ) := by norm_num [zeroBox,Box.Mem]
  have hm := (Expr.sound (tMiddle j) zeroBox rootBox ((left j+right j)/2) 0 a
    (midpoint_mem j) hY hA F (mid j) (mid_eval j)).2
  have hg (u : ℝ) (hu : u ∈ Icc (left j) (right j)) :
      |Ft.real u 0 a| ≤ (absMax (dt j):ℝ) :=
    box_abs (Expr.sound (tWhole j) zeroBox rootBox u 0 a
      (whole_mem j hu) hY hA Ft (dt j) (dt_eval j))
  have hab : left j ≤ right j := by unfold left right; linarith
  have h := upper_from_midpoint (f := fun u => F.real u 0 a)
    (d := fun u => Ft.real u 0 a) hab
    (fun u hu => F_temporal_derivative u 0 a ha
      ((hu.2.trans (row_right j)).trans_lt (by norm_num))) hg hm ht
  have hhalf : (right j-left j)/2 = (1:ℝ)/512 := by
    unfold left right
    ring
  rw [hhalf] at h
  have hc : (((mid j).hi + absMax (dt j)/512 : ℚ):ℝ) ≤ (cap j:ℝ) := by
    exact_mod_cast corrected_mid_le_cap j
  push_cast at hc
  linarith only [h,hc]

/-- Numerical pivot providers use the original fixed times from
M4NativeEarlyTable. This caller preserves their exact supplied heights. -/
noncomputable def with_pivots (R : ℝ) (hR : 1 < R) (hroot : R^3=R^2+1)
    (B : Fin 15 → ℝ)
    (hB : ∀ p x, Real.log R/(1-atPivot p) ≤ x →
      F.real (atPivot p) x (Real.log R) ≤ B p) : PointInputs R where
  boundaryCap := fun j => (cap j:ℝ)
  pivotCap := B
  boundary := fun j t ht => boundary_real j R t hR hroot ht
  rightPivot := hB

theorem all_early_closed_rows (R : ℝ) (hR : 1 < R) (hroot : R^3=R^2+1)
    (B : Fin 15 → ℝ)
    (hB : ∀ p x, Real.log R/(1-atPivot p) ≤ x →
      F.real (atPivot p) x (Real.log R) ≤ B p)
    (j : Fin 42) (t x : ℝ) (ht : t ∈ Icc (left j) (right j)) (hx : 0 ≤ x) :
    F.real t x (Real.log R) ≤ (with_pivots R hR hroot B hB).cap j :=
  (with_pivots R hR hroot B hB).native_row hR hroot j t x ht hx

#print axioms boundary_real
#print axioms with_pivots
#print axioms all_early_closed_rows
end PlatypusV2.M4EarlyBoundarySound

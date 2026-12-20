module

public import PlatypusV2.M4EarlyBoundarySound
public import PlatypusV2.M4EarlyPivotNative

@[expose] public section

/-! Complete early-grid source composition. The original closed rows and
fixed right pivots are inherited from NativeEarlyTable. No numerical
hypothesis is supplied by the caller. -/
namespace PlatypusV2.M4EarlyGridComplete
open Set M4NativeEarlyTable

theorem atPivot_eq (p : Fin 15) :
    atPivot p = (M4EarlyPivotLiteralData.atTime p:ℝ) := by
  norm_num [atPivot,M4EarlyPivotLiteralData.atTime]

def capQ (j : Fin 42) : ℚ :=
  max 0 (max (M4EarlyBoundaryLiterals.cap j) (M4EarlyPivotLiteralData.cap (pivot j)))

theorem capQ_nonneg (j : Fin 42) : 0 ≤ capQ j := le_max_left _ _

noncomputable def inputs (R : ℝ) (hR : 1 < R) (hroot : R^3=R^2+1) :
    PointInputs R :=
  M4EarlyBoundarySound.with_pivots R hR hroot
    (fun p => (M4EarlyPivotLiteralData.cap p:ℝ)) (by
      intro p x hx
      rw [atPivot_eq p] at hx ⊢
      exact M4EarlyPivotNative.native_right_pivot p R x hR hroot hx)

theorem cap_eq (R : ℝ) (hR : 1 < R) (hroot : R^3=R^2+1) (j : Fin 42) :
    (inputs R hR hroot).cap j = (capQ j:ℝ) := by
  change max (0:ℝ)
      (max (M4EarlyBoundaryLiterals.cap j:ℝ) (M4EarlyPivotLiteralData.cap (pivot j):ℝ)) =
    (capQ j:ℝ)
  unfold capQ
  push_cast
  rfl

theorem native_early_rows (R : ℝ) (hR : 1 < R) (hroot : R^3=R^2+1)
    (j : Fin 42) (t x : ℝ) (ht : t ∈ Icc (left j) (right j)) (hx : 0 ≤ x) :
    M4ActualGrid.F.real t x (Real.log R) ≤ (capQ j:ℝ) := by
  have h := (inputs R hR hroot).native_row hR hroot j t x ht hx
  rwa [cap_eq R hR hroot j] at h

/-- Last early cell includes t=42/256; the adjacent transition cell
may use its own cap at that common endpoint. -/
theorem native_early_transition_seam (R x : ℝ) (hR : 1 < R) (hroot : R^3=R^2+1)
    (hx : 0 ≤ x) :
    M4ActualGrid.F.real (42/256:ℝ) x (Real.log R) ≤
      (capQ (⟨41,by decide⟩ : Fin 42):ℝ) := by
  apply native_early_rows R hR hroot ⟨41,by decide⟩ _ x ?_ hx
  exact ⟨by norm_num [left], le_of_eq transition_seam.symm⟩

#print axioms atPivot_eq
#print axioms cap_eq
#print axioms native_early_rows
#print axioms native_early_transition_seam
end PlatypusV2.M4EarlyGridComplete

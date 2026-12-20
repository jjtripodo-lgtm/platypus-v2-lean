module

public import PlatypusV2.M4NativeDAnchors
public import PlatypusV2.M4PayoffLateSlim
public import PlatypusV2.M4ActualGridRealIdentity
public import PlatypusV2.M4NativeZero67

@[expose] public section

/-! Original last 24 nonzero closed grid rows. This is the analytic
consumer of point caps; no interval evaluator or duplicated provider. -/
namespace PlatypusV2.M4NativeLateBlock
open Set M4CutoffShape

noncomputable def left (p : Fin 24) : ℝ := ((p.val:ℝ)+43)/256
noncomputable def right (p : Fin 24) : ℝ := ((p.val:ℝ)+44)/256

theorem left_ge_43 (p : Fin 24) : (43/256:ℝ) ≤ left p := by
  unfold left
  linarith [show (0:ℝ) ≤ (p.val:ℝ) by positivity]

theorem right_le_67 (p : Fin 24) : right p ≤ (67/256:ℝ) := by
  have hp : (p.val:ℝ) ≤ 23 := by
    exact_mod_cast (Nat.le_of_lt_succ p.isLt)
  unfold right
  linarith

theorem last_seam : right (⟨23,by decide⟩ : Fin 24) = (67/256:ℝ) := by
  norm_num [right]

theorem original_late_row (p : Fin 24) (R t x B : ℝ)
    (hR : 1 < R) (hroot : R^3=R^2+1)
    (ht : t ∈ Icc (left p) (right p)) (hx : 0 ≤ x) (hB : 0 ≤ B)
    (hpoint : M4Cutoff.payoff (1-left p) (Real.log R/(1-left p)) 0 ≤ B) :
    M4Cutoff.payoff (1-t) (Real.log R/(1-t)) x ≤ B := by
  have ht1 : t < 1 := (ht.2.trans (right_le_67 p)).trans_lt (by norm_num)
  have ht43 : t ∈ Ico (43/256:ℝ) 1 := ⟨(left_ge_43 p).trans ht.1,ht1⟩
  have hp43 : left p ∈ Ico (43/256:ℝ) 1 := ⟨left_ge_43 p,ht.1.trans_lt ht1⟩
  have hD := M4NativeDAnchors.late_D_nonpos R t hR hroot ht43
  have h0 := (M4NativeDAnchors.late_boundary_antitone R hR hroot) hp43 ht43 ht.1
  have hr := sub_pos.mpr ht1
  have hw := div_pos (Real.log_pos hR) hr
  have hle := payoff_late_max_slim _ _ _ hw hr (by linarith [ht43.1]) hD hx
  exact hle.trans (max_le (h0.trans hpoint) hB)

/-- Point-cap API; callers need only bound F at the left endpoint and x=0. -/
theorem native_late_row (p : Fin 24) (R t x B : ℝ)
    (hR : 1 < R) (hroot : R^3=R^2+1)
    (ht : t ∈ Icc (left p) (right p)) (hx : 0 ≤ x) (hB : 0 ≤ B)
    (hpoint : M4ActualGrid.F.real (left p) 0 (Real.log R) ≤ B) :
    M4ActualGrid.F.real t x (Real.log R) ≤ B := by
  have h1 : t < 1 := (ht.2.trans (right_le_67 p)).trans_lt (by norm_num)
  have hw := div_pos (Real.log_pos hR) (sub_pos.mpr h1)
  have hwp := div_pos (Real.log_pos hR) (sub_pos.mpr (ht.1.trans_lt h1))
  rw [M4ActualGrid.F_real_eq _ _ _ hwp] at hpoint
  rw [M4ActualGrid.F_real_eq _ _ _ hw]
  exact original_late_row p R t x B hR hroot ht hx hB hpoint

/-- The fixed late-block supplier. Its numerical input is exactly 24
boundaries and no arithmetic assumptions about the zero suffix. -/
structure CheckedLateBlock (R : ℝ) (cap : Fin 24 → ℝ) : Prop where
  row : ∀ p t, t ∈ Icc (left p) (right p) → ∀ x ≥ 0,
    M4ActualGrid.F.real t x (Real.log R) ≤ cap p
  zero : ∀ t, t ∈ Ico (67/256:ℝ) 1 → ∀ x ≥ 0,
    M4ActualGrid.F.real t x (Real.log R) ≤ 0

theorem late_block_from_points (R : ℝ) (hR : 1 < R) (hroot : R^3=R^2+1)
    (cap : Fin 24 → ℝ) (hn : ∀ p, 0 ≤ cap p)
    (hpt : ∀ p, M4ActualGrid.F.real (left p) 0 (Real.log R) ≤ cap p) :
    CheckedLateBlock R cap where
  row p t ht x hx := native_late_row p R t x (cap p) hR hroot ht hx (hn p) (hpt p)
  zero t ht x hx := M4NativeZero67.native_zero_67 R t x hR hroot ht hx

#print axioms last_seam
#print axioms original_late_row
#print axioms native_late_row
#print axioms late_block_from_points
end PlatypusV2.M4NativeLateBlock

module

public import PlatypusV2.M4PayoffStrips
public import PlatypusV2.M4PlasticGroundStandalone
public import PlatypusV2.M4ActualGridRealIdentity

@[expose] public section

/-! Original row 42 only. No time monotonicity is used: the boundary and
strict guard must both hold on the entire closed time cell, and the payoff
enclosure must be joint in time and vertical coordinate on each rectangle. -/
namespace PlatypusV2.M4NativeTransition
open Set M4CutoffShape

theorem calibration_in_strip (R t : ℝ) (hR : 1 < R) (hroot : R^3=R^2+1)
    (ht : t ∈ Icc (42/256:ℝ) (43/256)) :
    Real.log R / (1-t) ∈ Icc (7/16:ℝ) (11/16) := by
  have ht1 : t < 1 := ht.2.trans_lt (by norm_num)
  have hr := sub_pos.mpr ht1
  obtain ⟨ha,hb⟩ := M4PlasticGroundStandalone.plastic_ground R hR hroot
  constructor
  · exact (le_div_iff₀ hr).2 (by linarith [ht.1])
  · exact (div_le_iff₀ hr).2 (by linarith [ht.2])

/-- Rectangular premise: every (t,x) in the entire closed
[42/256,43/256] × [7/16,11/16] strip, with a common cap. The two further
proofs are point-in-x but all-t. In particular proving the A inequality
at the midpoint in t does not suffice. -/
theorem native_transition (R B : ℝ) (hR : 1 < R) (hroot : R^3=R^2+1)
    (hB : 0 ≤ B)
    (hboundary : ∀ t ∈ Icc (42/256:ℝ) (43/256),
      M4ActualGrid.F.real t 0 (Real.log R) ≤ B)
    (hguard : ∀ t ∈ Icc (42/256:ℝ) (43/256),
      M4Cutoff.A (1-t) (11/16) <
        M4Cutoff.A (1-t) (Real.log R/(1-t)))
    (hstrip : ∀ t ∈ Icc (42/256:ℝ) (43/256), ∀ y ∈ Icc (7/16:ℝ) (11/16),
      M4ActualGrid.F.real t y (Real.log R) ≤ B)
    (t x : ℝ) (ht : t ∈ Icc (42/256:ℝ) (43/256)) (hx : 0 ≤ x) :
    M4ActualGrid.F.real t x (Real.log R) ≤ B := by
  have ht1 : t < 1 := ht.2.trans_lt (by norm_num)
  have hr := sub_pos.mpr ht1
  have hw := div_pos (Real.log_pos hR) hr
  have hW := calibration_in_strip R t hR hroot ht
  have h0 := hboundary t ht
  rw [M4ActualGrid.F_real_eq _ _ _ hw] at h0 ⊢
  refine payoff_transition_strip hw hr (by linarith [ht.1]) hW.1 hW.2 hx
    (hguard t ht) h0 hB ?_
  intro y hy
  have hy' := hstrip t ht y hy
  rw [M4ActualGrid.F_real_eq _ _ _ hw] at hy'
  exact hy'

#print axioms calibration_in_strip
#print axioms native_transition
end PlatypusV2.M4NativeTransition

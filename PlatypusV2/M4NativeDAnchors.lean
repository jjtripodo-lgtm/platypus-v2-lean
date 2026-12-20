module

public import PlatypusV2.M4DirectDAnchors
public import PlatypusV2.M4PlasticGroundStandalone
public import PlatypusV2.M4AnchorJoin
public import PlatypusV2.M4BoundaryAntitone

@[expose] public section

/-! Actual sign transport for the two nonzero parts of the original grid.
Uses exact rational Taylor anchors, not the numerical row certificate or
legacy M4BoundaryZero. -/
namespace PlatypusV2.M4NativeDAnchors
open Set M4CutoffShape

theorem actual_D_anchors (R : ℝ) (hR : 1 < R) (hroot : R^3=R^2+1) :
    0 < D (214/256) (Real.log R/(214/256)) ∧
    D (213/256) (Real.log R/(213/256)) < 0 := by
  obtain ⟨ha,hb⟩ := M4PlasticGroundStandalone.plastic_ground R hR hroot
  exact M4DirectAnchors.anchors _ ha hb

theorem early_D_nonneg (R t : ℝ) (hR : 1 < R) (hroot : R^3=R^2+1)
    (ht : t ∈ Icc (0:ℝ) (42/256)) :
    0 ≤ D (1-t) (Real.log R/(1-t)) := by
  have h1 : t < 1 := ht.2.trans_lt (by norm_num)
  have hh := D_time_anti _ (Real.log_pos hR)
    (show t ∈ Ico (0:ℝ) 1 from ⟨ht.1,h1⟩)
    (show (42/256:ℝ) ∈ Ico (0:ℝ) 1 by norm_num) ht.2
  dsimp only at hh
  rw [show (1:ℝ)-42/256=214/256 by norm_num] at hh
  exact (actual_D_anchors R hR hroot).1.le.trans hh

theorem late_D_nonpos (R t : ℝ) (hR : 1 < R) (hroot : R^3=R^2+1)
    (ht : t ∈ Ico (43/256:ℝ) 1) :
    D (1-t) (Real.log R/(1-t)) ≤ 0 := by
  have hh := D_time_anti _ (Real.log_pos hR)
    (show (43/256:ℝ) ∈ Ico (0:ℝ) 1 by norm_num)
    (show t ∈ Ico (0:ℝ) 1 from ⟨by linarith [ht.1],ht.2⟩) ht.1
  dsimp only at hh
  rw [show (1:ℝ)-43/256=213/256 by norm_num] at hh
  exact hh.trans (actual_D_anchors R hR hroot).2.le

theorem late_boundary_antitone (R : ℝ) (hR : 1 < R) (hroot : R^3=R^2+1) :
    AntitoneOn (fun t => M4Cutoff.payoff (1-t) (Real.log R/(1-t)) 0)
      (Ico (43/256:ℝ) 1) :=
  M4BoundaryZero.boundary_antitone_of_nonpos _ _ (Real.log_pos hR)
    (fun t ht => late_D_nonpos R t hR hroot ht)

#print axioms actual_D_anchors
#print axioms early_D_nonneg
#print axioms late_D_nonpos
#print axioms late_boundary_antitone
end PlatypusV2.M4NativeDAnchors

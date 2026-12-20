module

public import PlatypusV2.M4AnchorJoin
public import PlatypusV2.M4BoundaryAntitone
public import PlatypusV2.M4PayoffLateSlim
public import PlatypusV2.M4PlasticGroundStandalone

@[expose] public section

namespace PlatypusV2.M4Zero67DirectD
open Set M4CutoffShape M4BoundaryZero

/-- Deliberately coarse reciprocal-coordinate bound, sufficient for the
67/256 zero tail. It needs neither signed D42 nor signed D43 numerics. -/
theorem D_le_r_sub_three_quarters (r y : ℝ) (hr : r ≤ 1)
    (hy : (1:ℝ)/2 ≤ y)
    (hu0 : (1:ℝ)/5 ≤ Real.exp (-3*y))
    (hu1 : Real.exp (-3*y) ≤ (1:ℝ)/4) :
    D r y ≤ r-3/4 := by
  let u := Real.exp (-3*y)
  have hu : 0 < u := Real.exp_pos _
  have hm : 0 < 1-u := by linarith [show u ≤ (1:ℝ)/4 from hu1]
  have hp : 0 < 1+2*u := by linarith
  have hy' : 0 < y := by linarith
  have hq : q y = 1/u := by
    unfold q u
    rw [show -3*y = -(3*y) by ring, Real.exp_neg]
    field_simp [Real.exp_ne_zero]
  have eq₁ : 3*q y/(q y-1) = 3/(1-u) := by
    have hne : q y-1 ≠ 0 := (sub_pos.mpr (q_gt_one hy')).ne'
    rw [hq] at hne ⊢
    field_simp [hu.ne',hm.ne',hne]
  have eq₂ : 3*(1-r)*q y/(q y+2) = 3*(1-r)/(1+2*u) := by
    have hne : q y+2 ≠ 0 := by have h := q_gt_one hy'; linarith
    rw [hq] at hne ⊢
    field_simp [hu.ne',hp.ne',hne]
  have hc : 1/y ≤ 2 := (div_le_iff₀ hy').2 (by linarith)
  have h₁ : (15:ℝ)/4 ≤ 3/(1-u) :=
    (le_div_iff₀ hm).2 (by linarith [show (1:ℝ)/5 ≤ u from hu0])
  have h₂ : 2*(1-r) ≤ 3*(1-r)/(1+2*u) := by
    refine (le_div_iff₀ hp).2 ?_
    have hu' : 1+2*u ≤ (3:ℝ)/2 := by linarith [show u ≤ (1:ℝ)/4 from hu1]
    calc
      2*(1-r)*(1+2*u) ≤ 2*(1-r)*(3/2) :=
        mul_le_mul_of_nonneg_left hu' (by linarith)
      _ = 3*(1-r) := by ring
  unfold D
  rw [eq₁,eq₂]
  linarith


private theorem exp_mid_lower : (9:ℝ)/20 ≤ Real.exp (-63/80:ℝ) := by
  have h := (abs_sub_le_iff.mp
    (Real.exp_bound (x := (-63/80:ℝ)) (n := 12) (by norm_num) (by decide))).2
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  linarith

private theorem exp_mid_upper : Real.exp (-3/4:ℝ) ≤ 1/2 := by
  have h := (abs_sub_le_iff.mp
    (Real.exp_bound (x := (-3/4:ℝ)) (n := 12) (by norm_num) (by decide))).1
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  linarith

theorem D67_negative (R : ℝ) (hR : 1 < R) (hroot : R^3 = R^2+1) :
    D (189/256) (Real.log R/(189/256)) < 0 := by
  let y := Real.log R/(189/256)
  obtain ⟨ha₀,ha₁⟩ := M4PlasticGroundStandalone.plastic_ground R hR hroot
  have hLo : (3:ℝ)/8 ≤ Real.log R :=
    (show (3:ℝ)/8 ≤ 38224508584003/10^14 by norm_num).trans ha₀
  have hHi : Real.log R ≤ (77:ℝ)/200 :=
    ha₁.trans (show (38224508584005/10^14:ℝ) ≤ 77/200 by norm_num)
  have hy0 : (1:ℝ)/2 ≤ y := by dsimp [y]; linarith [hLo]
  have hy1 : y ≤ (21:ℝ)/40 := by dsimp [y]; linarith [hHi]
  have hL := exp_mid_lower.trans
    (Real.exp_le_exp.mpr (show (-63/80:ℝ) ≤ -3*y/2 by linarith))
  have hU := (Real.exp_le_exp.mpr (show -3*y/2 ≤ (-3/4:ℝ) by linarith)).trans exp_mid_upper
  have heq : Real.exp (-3*y) = Real.exp (-3*y/2)*Real.exp (-3*y/2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hu0 : (1:ℝ)/5 ≤ Real.exp (-3*y) := by
    rw [heq]
    have hh := mul_le_mul hL hL (by norm_num) (Real.exp_pos _).le
    linarith
  have hu1 : Real.exp (-3*y) ≤ (1:ℝ)/4 := by
    rw [heq]
    have hh := mul_le_mul hU hU (Real.exp_pos _).le (by norm_num)
    linarith
  exact (D_le_r_sub_three_quarters _ y (by norm_num) hy0 hu0 hu1).trans_lt (by norm_num)

/-- Resolve the zero tail using only the F67 endpoint negativity receipt.
The earlier D43 anchor belongs to the nonzero late grid, not this theorem. -/
theorem zero_from_signed_67 (R t x : ℝ) (hR : 1 < R) (hroot : R^3=R^2+1)
    (hF67 : M4Cutoff.payoff (189/256) (Real.log R/(189/256)) 0 < 0)
    (ht : t ∈ Ico (67/256:ℝ) 1) (hx : 0 ≤ x) :
    M4Cutoff.payoff (1-t) (Real.log R/(1-t)) x ≤ 0 := by
  have ha := Real.log_pos hR
  have hD (u : ℝ) (hu : u ∈ Ico (67/256:ℝ) 1) :
      D (1-u) (Real.log R/(1-u)) ≤ 0 := by
    refine ((D_time_anti _ ha) (show (67/256:ℝ) ∈ Ico 0 1 by norm_num)
      (show u ∈ Ico 0 1 from ⟨by linarith [hu.1],hu.2⟩) hu.1).trans ?_
    change D (1-(67/256:ℝ)) (Real.log R/(1-(67/256:ℝ))) ≤ 0
    rw [show (1:ℝ)-67/256=189/256 by norm_num]
    exact (D67_negative R hR hroot).le
  have hb := boundary_antitone_of_nonpos (Real.log R) (67/256) ha hD
      (show (67/256:ℝ) ∈ Ico (67/256:ℝ) 1 by norm_num) ht ht.1
  change M4Cutoff.payoff (1-t) (Real.log R/(1-t)) 0 ≤
      M4Cutoff.payoff (1-(67/256:ℝ)) (Real.log R/(1-(67/256:ℝ))) 0 at hb
  rw [show (1:ℝ)-67/256=189/256 by norm_num] at hb
  have hr : 0 < 1-t := sub_pos.mpr ht.2
  exact (payoff_late_max_slim _ _ _ (div_pos ha hr) hr (by linarith [ht.1])
    (hD t ht) hx).trans (max_le (hb.trans hF67.le) le_rfl)

#print axioms D67_negative
#print axioms zero_from_signed_67
end PlatypusV2.M4Zero67DirectD

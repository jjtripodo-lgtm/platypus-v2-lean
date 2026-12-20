module

public import PlatypusV2.M4EarlyPivotLiteralReceipt
public import PlatypusV2.M4RationalEvaluatorSound
public import PlatypusV2.M4ActualGridFyIdentity
public import PlatypusV2.M4MidpointBound
public import PlatypusV2.M4PayoffStrips
public import PlatypusV2.M4PlasticGroundStandalone
public import PlatypusV2.M4RowZeroGuardsSound

@[expose] public section

/-! Sound original right-pivot caps at their 15 fixed times. The theorem
covers all x to the right of the calibrated w, not just the isolating
strip. No boundary-in-time or subsequent transport theorem is imported. -/
namespace PlatypusV2.M4EarlyPivotNative
open Set M4RationalInterpreter M4ActualGrid M4EarlyPivotLiteralData
open M4CompactCertificate M4CutoffShape

private theorem point_mem (x : ℚ) : (point x).Mem (x : ℝ) :=
  ⟨le_rfl,le_rfl⟩

private theorem box_abs {b : Box} {x : ℝ} (h : b.Mem x) :
    |x| ≤ (maxAbs b : ℝ) := by
  unfold maxAbs
  push_cast
  apply abs_le.mpr
  exact ⟨(neg_le_neg (le_max_left |(b.lo:ℝ)| |(b.hi:ℝ)|)).trans
    ((by simpa using neg_le_neg (le_abs_self (-(b.lo:ℝ))) :
      -|(b.lo:ℝ)| ≤ (b.lo:ℝ)).trans h.1),
    h.2.trans ((le_abs_self _).trans (le_max_right _ _))⟩

private theorem time_range (p : Fin 15) :
    (0:ℝ) ≤ (atTime p:ℝ) ∧ (atTime p:ℝ) < 1 := by
  have hp : (p.val:ℝ) < 15 := by exact_mod_cast p.isLt
  have hn : (0:ℝ) ≤ p.val := by positivity
  have ht : (atTime p:ℝ) = (p.val:ℝ)/256 := by norm_num [atTime]
  rw [ht]
  constructor <;> linarith

private theorem actual_guards (p : Fin 15) (a : ℝ) (ha : 0 < a) (haB : aBox.Mem a) :
    a/(1-(atTime p:ℝ)) ≤ (strip p).lo ∧
    M4Cutoff.A (1-(atTime p:ℝ)) (a/(1-(atTime p:ℝ))) ≤
      M4Cutoff.A (1-(atTime p:ℝ)) (strip p).lo ∧
    M4Cutoff.A (1-(atTime p:ℝ)) (strip p).hi <
      M4Cutoff.A (1-(atTime p:ℝ)) (a/(1-(atTime p:ℝ))) := by
  let t : ℝ := (atTime p:ℝ)
  have hr : 0 < 1-t := sub_pos.mpr (time_range p).2
  have hw : 0 < a/(1-t) := div_pos ha hr
  have hp : ((aBox.hi/(1-atTime p):ℚ):ℝ) ≤ ((strip p).lo:ℝ) := by
    exact_mod_cast strip_start p
  push_cast at hp
  have hlo : a/(1-t) ≤ ((strip p).lo:ℝ) :=
    (div_le_div_of_nonneg_right haB.2 hr.le).trans hp
  have horder : ((strip p).lo:ℝ) ≤ (strip p).hi := by exact_mod_cast strip_order p
  have hL : 0 < ((strip p).lo:ℝ) := hw.trans_le hlo
  have hH : 0 < ((strip p).hi:ℝ) := hL.trans_le horder
  have hm0 : (point (0:ℚ)).Mem (0:ℝ) := by simpa using point_mem (0:ℚ)
  have hW := Expr.sound _ _ _ t 0 a (point_mem (atTime p)) hm0 haB _ _ (W_eval p)
  have hLo := Expr.sound _ _ _ t ((strip p).lo:ℝ) a
    (point_mem (atTime p)) (point_mem (strip p).lo) haB _ _ (Lo_eval p)
  have hHi := Expr.sound _ _ _ t ((strip p).hi:ℝ) a
    (point_mem (atTime p)) (point_mem (strip p).hi) haB _ _ (Hi_eval p)
  change (levelW p).Mem ((M4RowZeroLiteralPilot.guardA w).real t 0 a) at hW
  change (levelLo p).Mem
    ((M4RowZeroLiteralPilot.guardA .verticalVar).real t ((strip p).lo:ℝ) a) at hLo
  change (levelHi p).Mem
    ((M4RowZeroLiteralPilot.guardA .verticalVar).real t ((strip p).hi:ℝ) a) at hHi
  rw [M4RowZeroGuardsSound.guardA_real_at_w _ _ _ hw] at hW
  rw [M4RowZeroGuardsSound.guardA_real _ _ _ hL] at hLo
  rw [M4RowZeroGuardsSound.guardA_real _ _ _ hH] at hHi
  have gl : ((levelW p).hi:ℝ) ≤ (levelLo p).lo := by exact_mod_cast lo_guard p
  have gh : ((levelHi p).hi:ℝ) < (levelW p).lo := by exact_mod_cast hi_guard p
  exact ⟨hlo,hW.2.trans (gl.trans hLo.1),hHi.2.trans_lt (gh.trans_le hW.1)⟩

private theorem strip_sound (p : Fin 15) (a y : ℝ) (ha : 0 < a)
    (haB : aBox.Mem a) (hy : (strip p).Mem y) :
    F.real (atTime p:ℝ) y a ≤ (cap p : ℝ) := by
  let t : ℝ := (atTime p:ℝ)
  let l : ℝ := (strip p).lo
  let u : ℝ := (strip p).hi
  have hw : 0 < a/(1-t) := div_pos ha (sub_pos.mpr (time_range p).2)
  have hm := (Expr.sound _ _ _ t (yMiddle p:ℝ) a (point_mem (atTime p))
    (point_mem (yMiddle p)) haB _ _ (mid_eval p)).2
  have hyM : ((yMiddle p:ℚ):ℝ) = (l+u)/2 := by
    push_cast [yMiddle,l,u]; rfl
  rw [hyM] at hm
  have h := upper_from_midpoint (f := fun x => F.real t x a)
    (d := fun x => Fy.real t x a) (a := l) (b := u) (hy.1.trans hy.2)
    (fun x _ => F_vertical_derivative t x a hw)
    (fun x hx => box_abs (Expr.sound _ _ _ t x a (point_mem (atTime p)) hx haB _ _ (dy_eval p)))
    hm hy
  have hc : (mid p).hi + ((strip p).hi-(strip p).lo)/2 * maxAbs (dy p) ≤ cap p := by
    rw [← cap_eq p]
    exact le_max_right _ _
  have hcR :
      (((mid p).hi + ((strip p).hi-(strip p).lo)/2 * maxAbs (dy p):ℚ):ℝ) ≤
        (cap p : ℝ) := by exact_mod_cast hc
  push_cast at hcR
  exact h.trans hcR

/-- Consumes only the exact cubic calibration and the right-side domain. -/
theorem native_right_pivot (p : Fin 15) (R x : ℝ) (hR : 1 < R)
    (hpoly : R^3 = R^2 + 1)
    (hx : Real.log R/(1-(atTime p:ℝ)) ≤ x) :
    F.real (atTime p:ℝ) x (Real.log R) ≤ (cap p : ℝ) := by
  let a := Real.log R
  let t : ℝ := (atTime p:ℝ)
  have ha : 0 < a := Real.log_pos hR
  have haB : aBox.Mem a := by
    have hg := M4PlasticGroundStandalone.plastic_ground R hR hpoly
    norm_num [a,aBox,Box.Mem] at hg ⊢
    exact hg
  have ht := time_range p
  have hr : 0 < 1-t := sub_pos.mpr ht.2
  have hw := div_pos ha hr
  obtain ⟨hl,hgl,hgh⟩ := actual_guards p a ha haB
  have horder : ((strip p).lo:ℝ) ≤ (strip p).hi := by exact_mod_cast strip_order p
  rw [F_real_eq _ _ _ hw]
  refine payoff_right_strip hw hr (by linarith [ht.1]) hl horder hx hgl hgh ?_
  intro y hy
  have h := strip_sound p a y ha haB hy
  rwa [F_real_eq _ _ _ hw] at h

#print axioms native_right_pivot
end PlatypusV2.M4EarlyPivotNative

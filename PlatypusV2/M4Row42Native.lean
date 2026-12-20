module

public import PlatypusV2.M4Row42LiteralReceipt
public import PlatypusV2.M4RationalEvaluatorSound
public import PlatypusV2.M4ActualGridFtIdentity
public import PlatypusV2.M4ActualGridFyIdentity
public import PlatypusV2.M4MidpointBound
public import PlatypusV2.M4NativeTransition
public import Mathlib.Algebra.Order.Floor.Semiring

@[expose] public section

/-! Exact native soundness for the transition row only. The whole-cell A
guard and every rectangle use the calibrated log bracket, not its midpoint. -/
namespace PlatypusV2.M4Row42Native
open Set M4ActualGrid M4RationalInterpreter M4CompactCertificate
open M4Row42LiteralData

private theorem box_abs {b : Box} {x : ℝ} (h : b.Mem x) :
    |x| ≤ (maxAbs b : ℝ) := by
  unfold maxAbs
  push_cast
  apply abs_le.mpr
  exact ⟨(neg_le_neg (le_max_left |(b.lo:ℝ)| |(b.hi:ℝ)|)).trans
    ((by simpa using neg_le_neg (le_abs_self (-(b.lo:ℝ))) :
      -|(b.lo:ℝ)| ≤ (b.lo:ℝ)).trans h.1),
    h.2.trans ((le_abs_self _).trans (le_max_right _ _))⟩

private theorem time_mem {t : ℝ} (ht : t ∈ Icc (42/256:ℝ) (43/256)) :
    tWhole.Mem t := by
  have hlo : (tWhole.lo:ℝ) = 42/256 := by norm_num [tWhole]
  have hhi : (tWhole.hi:ℝ) = 43/256 := by norm_num [tWhole]
  rwa [Box.Mem,hlo,hhi]

private theorem guard_real (t x a : ℝ) (hx : 0 < x) :
    (guardA .verticalVar).real t x a = M4Cutoff.A (1-t) x := by
  simp only [guardA,M4ActualGrid.slope,ell,r,Expr.real,mul_one_div]
  rw [M4Cutoff.A,slope_alt _ hx,L_alt x]
  ring

private theorem guard_at_w (t x a : ℝ) (hw : 0 < a/(1-t)) :
    (guardA w).real t x a = M4Cutoff.A (1-t) (a/(1-t)) := by
  simp only [guardA,M4ActualGrid.slope,ell,r,w,Expr.real,mul_one_div]
  rw [M4Cutoff.A,slope_alt _ hw,L_alt (a/(1-t))]
  ring

theorem guard_sound (a t : ℝ) (ha : 0 < a) (haB : aBox.Mem a)
    (ht : t ∈ Icc (42/256:ℝ) (43/256)) :
    M4Cutoff.A (1-t) (11/16) < M4Cutoff.A (1-t) (a/(1-t)) := by
  have hw := div_pos ha (sub_pos.mpr (ht.2.trans_lt (by norm_num : (43/256:ℝ) < 1)))
  have hl := Expr.sound _ _ _ t (11/16) a (time_mem ht)
    (by norm_num [Box.Mem]) haB _ _ guardRight_eval
  have hu := Expr.sound _ _ _ t 0 a (time_mem ht)
    (by norm_num [Box.Mem]) haB _ _ guardW_eval
  rw [guard_real _ _ _ (by norm_num)] at hl
  rw [guard_at_w _ _ _ hw] at hu
  have hg : (guardRight.hi : ℝ) < guardW.lo := by exact_mod_cast guard_strict
  exact hl.2.trans_lt (hg.trans_le hu.1)

theorem boundary_sound (a t : ℝ) (ha : 0 < a) (haB : aBox.Mem a)
    (ht : t ∈ Icc (42/256:ℝ) (43/256)) :
    F.real t 0 a ≤ (cap : ℝ) := by
  have hmid := (Expr.sound _ _ _ (85/512) 0 a (by norm_num [tMiddle,Box.Mem])
    (by norm_num [Box.Mem]) haB _ _ zeroMid_eval).2
  have hG (u : ℝ) (hu : u ∈ Icc (42/256:ℝ) (43/256)) :
      |Ft.real u 0 a| ≤ (maxAbs zeroDt : ℝ) :=
    box_abs (Expr.sound _ _ _ u 0 a (time_mem hu)
      (by norm_num [Box.Mem]) haB _ _ zeroDt_eval)
  have h := upper_from_midpoint (f := fun u => F.real u 0 a)
    (d := fun u => Ft.real u 0 a) (a := 42/256) (b := 43/256)
    (by norm_num) (fun u hu => F_temporal_derivative u 0 a ha
      (hu.2.trans_lt (by norm_num : (43/256:ℝ) < 1))) hG
    (by convert hmid using 1; norm_num) ht
  have he : ((zeroMid.hi + maxAbs zeroDt/512 : ℚ):ℝ) = (cap:ℝ) :=
    by exact_mod_cast zeroCap_eq
  push_cast at he
  linarith only [h,he]

private theorem cell_halfWidth (k : Fin 16) :
    (((cell k).hi:ℝ)-((cell k).lo:ℝ))/2 = 1/128 := by
  simp [cell]
  ring

private theorem cell_middle (k : Fin 16) :
    ((cellMiddle k).lo:ℝ) = (((cell k).lo:ℝ)+((cell k).hi:ℝ))/2 := by
  simp [cellMiddle,cell]
  ring

private theorem rectangle_sound (k : Fin 16) (a t x : ℝ) (ha : 0 < a)
    (haB : aBox.Mem a) (ht : t ∈ Icc (42/256:ℝ) (43/256))
    (hx : (cell k).Mem x) : F.real t x a ≤ (cap : ℝ) := by
  let c : ℝ := ((cell k).lo:ℝ)
  let e : ℝ := ((cell k).hi:ℝ)
  let y₀ : ℝ := (c+e)/2
  have hce : c ≤ e := hx.1.trans hx.2
  have hy₀ : (cell k).Mem y₀ := ⟨by dsimp [y₀]; linarith, by dsimp [y₀]; linarith⟩
  have hY : (cellMiddle k).Mem y₀ := by
    have heq : (cellMiddle k).hi = (cellMiddle k).lo := rfl
    rw [Box.Mem,heq,cell_middle]
    exact ⟨le_rfl,le_rfl⟩
  have hmid := (Expr.sound _ _ _ (85/512) y₀ a (by norm_num [tMiddle,Box.Mem])
    hY haB _ _ (mid_eval k)).2
  have hT (u : ℝ) (hu : u ∈ Icc (42/256:ℝ) (43/256)) :
      |Ft.real u y₀ a| ≤ (maxAbs (dt k) : ℝ) :=
    box_abs (Expr.sound _ _ _ u y₀ a (time_mem hu) hy₀ haB _ _ (dt_eval k))
  have h1 := upper_from_midpoint (f := fun u => F.real u y₀ a)
    (d := fun u => Ft.real u y₀ a) (a := 42/256) (b := 43/256) (by norm_num)
    (fun u hu => F_temporal_derivative u y₀ a ha (hu.2.trans_lt (by norm_num : (43/256:ℝ) < 1))) hT
    (by convert hmid using 1; norm_num) ht
  have htime : ((43/256:ℝ)-42/256)/2 = 1/512 := by norm_num
  rw [htime] at h1
  have hW := div_pos ha (sub_pos.mpr (ht.2.trans_lt (by norm_num : (43/256:ℝ) < 1)))
  have h2 := upper_from_midpoint (f := fun y => F.real t y a)
    (d := fun y => Fy.real t y a) (a := c) (b := e) hce
    (fun y _ => F_vertical_derivative t y a hW)
    (fun y hy => box_abs (Expr.sound _ _ _ t y a (time_mem ht) hy haB _ _ (dy_eval k)))
    h1 hx
  have hwidth : (e-c)/2 = 1/128 := cell_halfWidth k
  rw [hwidth] at h2
  have hb : (((mid k).hi + maxAbs (dt k)/512 + maxAbs (dy k)/128 : ℚ):ℝ) ≤
      (cap:ℝ) := by exact_mod_cast localCap_le k
  push_cast at hb
  linarith only [h2,hb]

private theorem cover {x : ℝ} (hx : x ∈ Icc (7/16:ℝ) (11/16)) :
    ∃ k : Fin 16, (cell k).Mem x := by
  let s : ℝ := 64*(x-7/16)
  have hs0 : 0 ≤ s := by dsimp [s]; linarith [hx.1]
  have hs1 : s ≤ 16 := by dsimp [s]; linarith [hx.2]
  let j : ℕ := min ⌊s⌋₊ 15
  have hj : j < 16 := (min_le_right _ _).trans_lt (by decide)
  have hlow : (j:ℝ) ≤ s := by
    refine le_trans ?_ (Nat.floor_le hs0)
    exact_mod_cast (min_le_left ⌊s⌋₊ 15)
  have hhigh : s ≤ (j:ℝ)+1 := by
    by_cases h : ⌊s⌋₊ ≤ 15
    · dsimp [j]
      rw [min_eq_left h]
      exact (Nat.lt_floor_add_one s).le
    · dsimp [j]
      rw [min_eq_right (le_of_lt (lt_of_not_ge h))]
      norm_num; exact hs1
  refine ⟨⟨j,hj⟩,?_⟩
  simp [cell,Box.Mem]
  dsimp [s] at hlow hhigh
  constructor <;> linarith

theorem all_strip (a t x : ℝ) (ha : 0 < a) (haB : aBox.Mem a)
    (ht : t ∈ Icc (42/256:ℝ) (43/256)) (hx : x ∈ Icc (7/16:ℝ) (11/16)) :
    F.real t x a ≤ (cap : ℝ) := by
  obtain ⟨k,hk⟩ := cover hx
  exact rectangle_sound k a t x ha haB ht hk

theorem native_row42 (R t x : ℝ) (hR : 1 < R) (hp : R^3 = R^2 + 1)
    (ht : t ∈ Icc (42/256:ℝ) (43/256)) (hx : 0 ≤ x) :
    F.real t x (Real.log R) ≤ (58177524725515473/12800000000000000000 : ℝ) := by
  have ha := Real.log_pos hR
  have haB : aBox.Mem (Real.log R) := by
    have hg := M4PlasticGroundStandalone.plastic_ground R hR hp
    norm_num [aBox,Box.Mem] at hg ⊢
    exact hg
  have hcap : (0:ℝ) ≤ (cap:ℝ) := by exact_mod_cast cap_nonneg
  have h := M4NativeTransition.native_transition R (cap:ℝ) hR hp hcap
    (fun u hu => boundary_sound _ u ha haB hu)
    (fun u hu => guard_sound _ u ha haB hu)
    (fun u hu y hy => all_strip _ u y ha haB hu hy) t x ht hx
  norm_num [cap] at h ⊢
  exact h

#print axioms guard_sound
#print axioms boundary_sound
#print axioms all_strip
#print axioms native_row42
end PlatypusV2.M4Row42Native

module

public import PlatypusV2.M4RationalEvaluator
public import PlatypusV2.M4CompactEnclosures
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace PlatypusV2.M4RationalInterpreter
open PlatypusV2.M4CompactCertificate



def Box.Mem (x : ℝ) (b : Box) : Prop := (b.lo : ℝ) ≤ x ∧ x ≤ (b.hi : ℝ)






theorem Box.add_sound {a b : Box} {x y : ℝ} (hx : a.Mem x) (hy : b.Mem y) :
    (a.add b).Mem (x+y) := by
  unfold Mem add at *
  push_cast
  exact ⟨add_le_add hx.1 hy.1, add_le_add hx.2 hy.2⟩

theorem Box.neg_sound {a : Box} {x : ℝ} (hx : a.Mem x) : a.neg.Mem (-x) := by
  unfold Mem neg at *
  push_cast
  exact ⟨neg_le_neg hx.2, neg_le_neg hx.1⟩

private theorem mul_lower (a A b B x y L : ℝ) (hax : a ≤ x) (hxA : x ≤ A)
    (hby : b ≤ y) (hyB : y ≤ B) (h₁ : L ≤ a*b) (h₂ : L ≤ a*B)
    (h₃ : L ≤ A*b) (h₄ : L ≤ A*B) : L ≤ x*y := by
  have first (z : ℝ) (ha : L ≤ a*z) (hA : L ≤ A*z) : L ≤ x*z := by
    rcases le_total 0 z with hz | hz
    · exact ha.trans (mul_le_mul_of_nonneg_right hax hz)
    · exact hA.trans (mul_le_mul_of_nonpos_right hxA hz)
  rcases le_total 0 x with hx | hx
  · exact (first b h₁ h₃).trans (mul_le_mul_of_nonneg_left hby hx)
  · exact (first B h₂ h₄).trans (mul_le_mul_of_nonpos_left hyB hx)

private theorem mul_upper (a A b B x y U : ℝ) (hax : a ≤ x) (hxA : x ≤ A)
    (hby : b ≤ y) (hyB : y ≤ B) (h₁ : a*b ≤ U) (h₂ : a*B ≤ U)
    (h₃ : A*b ≤ U) (h₄ : A*B ≤ U) : x*y ≤ U := by
  have first (z : ℝ) (ha : a*z ≤ U) (hA : A*z ≤ U) : x*z ≤ U := by
    rcases le_total 0 z with hz | hz
    · exact (mul_le_mul_of_nonneg_right hxA hz).trans hA
    · exact (mul_le_mul_of_nonpos_right hax hz).trans ha
  rcases le_total 0 x with hx | hx
  · exact (mul_le_mul_of_nonneg_left hyB hx).trans (first B h₂ h₄)
  · exact (mul_le_mul_of_nonpos_left hby hx).trans (first b h₁ h₃)

theorem Box.mul_sound {a b : Box} {x y : ℝ} (hx : a.Mem x) (hy : b.Mem y) :
    (a.mul b).Mem (x*y) := by
  unfold Mem at *
  simp only [mul,Rat.cast_min,Rat.cast_max,Rat.cast_mul]
  exact ⟨mul_lower _ _ _ _ _ _ _ hx.1 hx.2 hy.1 hy.2
    ((min_le_left _ _).trans (min_le_left _ _))
    ((min_le_left _ _).trans (min_le_right _ _))
    ((min_le_right _ _).trans (min_le_left _ _))
    ((min_le_right _ _).trans (min_le_right _ _)),
    mul_upper _ _ _ _ _ _ _ hx.1 hx.2 hy.1 hy.2
    ((le_max_left _ _).trans (le_max_left _ _))
    ((le_max_right _ _).trans (le_max_left _ _))
    ((le_max_left _ _).trans (le_max_right _ _))
    ((le_max_right _ _).trans (le_max_right _ _))⟩

theorem Box.inv_sound {a : Box} {x : ℝ} (hx : a.Mem x) (hp : 0 < a.lo) :
    a.inv.Mem (1/x) := by
  have hp' : 0 < (a.lo:ℝ) := by exact_mod_cast hp
  have hx' := hp'.trans_le hx.1
  unfold Mem inv
  push_cast
  exact ⟨one_div_le_one_div_of_le hx' hx.2,one_div_le_one_div_of_le hp' hx.1⟩



theorem Box.expSmall_sound {a : Box} {x : ℝ} (hx : a.Mem x)
    (hl : |a.lo| ≤ 1) (hu : |a.hi| ≤ 1) : a.expSmall.Mem (Real.exp x) :=
  ⟨exp_lower_of_bracket 18 (by decide) _ _ hx.1 hl,
    exp_upper_of_bracket 18 (by decide) _ _ hx.2 hu⟩





theorem logPoint_sound (x : ℚ) (hx : 1 ≤ x) :
    (logLo x : ℝ) ≤ Real.log (x:ℝ) ∧ Real.log (x:ℝ) ≤ (logHi x:ℝ) := by
  have hx1 : 0 < x+1 := by linarith
  have hW : 0 ≤ logW x := div_nonneg (sub_nonneg.mpr hx) hx1.le
  have hW' : logW x < 1 := (div_lt_iff₀ hx1).2 (by linarith)
  obtain ⟨h₁,h₂⟩ := log_rational_enclosure 20 (logW x) hW hW'
  have hxR : 1 ≤ (x : ℝ) := by exact_mod_cast hx
  have hxadd : (x:ℝ)+1 ≠ 0 := by linarith
  have heq : (1+((logW x):ℝ))/(1-((logW x):ℝ)) = (x:ℝ) := by
    push_cast [logW]
    field_simp
    ring
  rw [heq] at h₁ h₂
  push_cast at h₂
  unfold logLo logHi
  push_cast
  exact ⟨by linarith, by linarith⟩


theorem Box.logGeOne_sound {b : Box} {x : ℝ} (hx : b.Mem x) (h : 1 ≤ b.lo) :
    b.logGeOne.Mem (Real.log x) := by
  have hp : 0 < (b.lo:ℝ) := by exact_mod_cast (show 0 < b.lo by linarith)
  have hb : b.lo ≤ b.hi := by exact_mod_cast hx.1.trans hx.2
  exact ⟨(logPoint_sound _ h).1.trans (Real.log_le_log hp hx.1),
    (Real.log_le_log (hp.trans_le hx.1) hx.2).trans (logPoint_sound _ (h.trans hb)).2⟩



theorem Box.scaleInv8_sound {b : Box} {x : ℝ} (hx : b.Mem x) :
    b.scaleInv8.Mem (x/8) := by
  unfold Mem scaleInv8 at *
  push_cast
  exact ⟨by linarith [hx.1],by linarith [hx.2]⟩



theorem Box.expWide_sound {b : Box} {x : ℝ} (hx : b.Mem x)
    (hl : |b.lo| ≤ 8) (hu : |b.hi| ≤ 8) : b.expWide.Mem (Real.exp x) := by
  have hl' : |b.scaleInv8.lo| ≤ 1 := by
    simp only [scaleInv8, abs_div, abs_of_nonneg (by decide : (0:ℚ) ≤ 8)]
    linarith [div_le_div_of_nonneg_right hl (by decide : (0:ℚ) ≤ 8)]
  have hu' : |b.scaleInv8.hi| ≤ 1 := by
    simp only [scaleInv8, abs_div, abs_of_nonneg (by decide : (0:ℚ) ≤ 8)]
    linarith [div_le_div_of_nonneg_right hu (by decide : (0:ℚ) ≤ 8)]
  have hs := Box.expSmall_sound (Box.scaleInv8_sound hx) hl' hu'
  have h₂ := Box.mul_sound hs hs
  have h₄ := Box.mul_sound h₂ h₂
  have h₈ := Box.mul_sound h₄ h₄
  have h : Real.exp (x/8) * Real.exp (x/8) *
      (Real.exp (x/8) * Real.exp (x/8)) *
      (Real.exp (x/8) * Real.exp (x/8) *
      (Real.exp (x/8) * Real.exp (x/8))) = Real.exp x := by
    simp only [← Real.exp_add]
    congr 1
    ring
  rw [h] at h₈
  exact h₈




theorem Box.round_sound {a : Box} {x : ℝ} (hx : a.Mem x) : a.round.Mem x := by
  have hp : 0 < precision := by norm_num [precision]
  have h₁ : a.round.lo ≤ a.lo := (div_le_iff₀ hp).2 (Int.floor_le _)
  have h₂ : a.hi ≤ a.round.hi := (le_div_iff₀ hp).2 (Int.le_ceil _)
  exact ⟨(by exact_mod_cast h₁ : (a.round.lo : ℝ) ≤ a.lo).trans hx.1,
    hx.2.trans (by exact_mod_cast h₂ : (a.hi : ℝ) ≤ a.round.hi)⟩







theorem Expr.sound (T Y A : Box) (t y a : ℝ)
    (hT : T.Mem t) (hY : Y.Mem y) (hA : A.Mem a)
    (e : Expr) (z : Box) (h : e.box T Y A = some z) :
    z.Mem (e.real t y a) := by
  induction e generalizing z with
  | const q =>
      simp [box] at h
      subst z
      exact ⟨le_rfl,le_rfl⟩
  | timeVar => simp [box] at h; subst z; exact hT
  | verticalVar => simp [box] at h; subst z; exact hY
  | plasticLogVar => simp [box] at h; subst z; exact hA
  | add x y ihx ihy =>
      cases hx : x.box T Y A with
      | none => simp [box,hx] at h
      | some X =>
          cases hy : y.box T Y A with
          | none => simp [box,hx,hy] at h
          | some Y' =>
              simp [box,hx,hy] at h
              subst z
              exact Box.round_sound (Box.add_sound (ihx X hx) (ihy Y' hy))
  | neg x ih =>
      cases hx : x.box T Y A with
      | none => simp [box,hx] at h
      | some X =>
          simp [box,hx] at h
          subst z
          exact Box.round_sound (Box.neg_sound (ih X hx))
  | mul x y ihx ihy =>
      cases hx : x.box T Y A with
      | none => simp [box,hx] at h
      | some X =>
          cases hy : y.box T Y A with
          | none => simp [box,hx,hy] at h
          | some Y' =>
              simp [box,hx,hy] at h
              subst z
              exact Box.round_sound (Box.mul_sound (ihx X hx) (ihy Y' hy))
  | inv x ih =>
      cases hx : x.box T Y A with
      | none => simp [box,hx] at h
      | some X =>
          by_cases hp : 0 < X.lo
          · simp [box,hx,hp] at h
            subst z
            exact Box.round_sound (Box.inv_sound (ih X hx) hp)
          · simp [box,hx,hp] at h
  | exp x ih =>
      cases hx : x.box T Y A with
      | none => simp [box,hx] at h
      | some X =>
          by_cases hp : |X.lo| ≤ 8 ∧ |X.hi| ≤ 8
          · simp [box,hx,hp] at h
            subst z
            exact Box.round_sound (Box.expWide_sound (ih X hx) hp.1 hp.2)
          · simp [box,hx,hp] at h
  | log x ih =>
      cases hx : x.box T Y A with
      | none => simp [box,hx] at h
      | some X =>
          by_cases hp : 1 ≤ X.lo
          · simp [box,hx,hp] at h
            subst z
            exact Box.round_sound (Box.logGeOne_sound (ih X hx) hp)
          · simp [box,hx,hp] at h

#print axioms Expr.sound
#print axioms Box.round_sound
#print axioms Box.mul_sound
#print axioms Box.logGeOne_sound
end PlatypusV2.M4RationalInterpreter

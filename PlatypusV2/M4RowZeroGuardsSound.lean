module

public import PlatypusV2.M4RowZeroLiteralPilot
public import PlatypusV2.M4RationalEvaluatorSound
public import PlatypusV2.M4ActualGridRealIdentity

@[expose] public section

/-! Sound level guards for the actual row-zero strip.  This module uses
the original AST and native A, without an analytic strip-classification import. -/
namespace PlatypusV2.M4RowZeroGuardsSound
open M4RationalInterpreter M4ActualGrid M4RowZeroLiteralPilot

theorem guardA_real (t x a : ℝ) (hx : 0 < x) :
    (guardA .verticalVar).real t x a = M4Cutoff.A (1-t) x := by
  simp only [guardA,M4ActualGrid.slope,ell,r,Expr.real,mul_one_div]
  rw [M4Cutoff.A,slope_alt _ hx,L_alt x]
  ring

theorem guardA_real_at_w (t x a : ℝ) (hw : 0 < a/(1-t)) :
    (guardA w).real t x a = M4Cutoff.A (1-t) (a/(1-t)) := by
  simp only [guardA,M4ActualGrid.slope,ell,r,w,Expr.real,mul_one_div]
  rw [M4Cutoff.A,slope_alt _ hw,L_alt (a/(1-t))]
  ring

theorem strip_starts_right (a : ℝ) (haB : aBox.Mem a) : a ≤ 274/256 := by
  have h : (aBox.hi : ℝ) ≤ 274/256 := by
    norm_num [aBox]
  exact haB.2.trans h

theorem actual_guards (a : ℝ) (ha : 0 < a) (haB : aBox.Mem a) :
    M4Cutoff.A 1 a ≤ M4Cutoff.A 1 (274/256) ∧
      M4Cutoff.A 1 (275/256) < M4Cutoff.A 1 a := by
  have hw : levelAtW.Mem ((guardA w).real 0 0 a) :=
    Expr.sound _ _ _ 0 0 a (by norm_num [Box.Mem]) (by norm_num [Box.Mem])
      haB _ _ levelAtW_eval
  have hl : levelAtLo.Mem ((guardA .verticalVar).real 0 (274/256) a) :=
    Expr.sound _ _ _ 0 (274/256) a (by norm_num [Box.Mem]) (by norm_num [Box.Mem])
      haB _ _ levelAtLo_eval
  have hh : levelAtHi.Mem ((guardA .verticalVar).real 0 (275/256) a) :=
    Expr.sound _ _ _ 0 (275/256) a (by norm_num [Box.Mem]) (by norm_num [Box.Mem])
      haB _ _ levelAtHi_eval
  rw [guardA_real_at_w _ _ _ (by simpa using ha)] at hw
  rw [guardA_real _ _ _ (by norm_num)] at hl hh
  simp only [sub_zero,div_one] at hw hl hh
  exact ⟨hw.2.trans ((by exact_mod_cast lo_guard :
    (levelAtW.hi : ℝ) ≤ levelAtLo.lo).trans hl.1),
    hh.2.trans_lt ((by exact_mod_cast hi_guard :
      (levelAtHi.hi : ℝ) < levelAtW.lo).trans_le hw.1)⟩

#print axioms guardA_real
#print axioms guardA_real_at_w
#print axioms strip_starts_right
#print axioms actual_guards
end PlatypusV2.M4RowZeroGuardsSound

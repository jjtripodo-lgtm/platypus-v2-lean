module

public import PlatypusV2.M4ActualGridAST
public import PlatypusV2.M4CutoffDefs
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Proof development for the named mathematical module.
 -/
namespace PlatypusV2.M4ActualGrid
open M4RationalInterpreter

theorem L_alt (x : ℝ) : M4Cutoff.L x = -2*x-Real.log (1+2*Real.exp (-3*x)) := by
  have he := Real.exp_pos (3*x)
  have hp : 0 < 1+2*Real.exp (-3*x) := by positivity
  have hh : Real.exp (3*x)+2 = Real.exp (3*x)*(1+2*Real.exp (-3*x)) := by
    rw [show -3*x = -(3*x) by ring, Real.exp_neg]
    field_simp [he.ne']
  rw [M4Cutoff.L,hh,Real.log_mul he.ne' hp.ne',Real.log_exp]
  ring

theorem H_alt (x : ℝ) : M4Cutoff.H x =
    Real.log (1+2*Real.exp (-3*x))+6*x/(Real.exp (3*x)+2) := by
  unfold M4Cutoff.H
  have h := L_alt x
  unfold M4Cutoff.L at h
  linarith

theorem slope_alt (x : ℝ) (hx : 0 < x) :
    M4Cutoff.beadSlope x = 9*x*Real.exp (2*x)/(Real.exp (3*x)-1) := by
  let e := Real.exp (3*x)
  have epos : 0 < e := Real.exp_pos _
  have egt : 1 < e := by
    rw [show (1:ℝ) = Real.exp 0 by simp]
    exact Real.exp_lt_exp.mpr (by linarith)
  have h₂ : Real.exp (2*x) = Real.exp (-x)*e := by
    rw [show 2*x = -x+3*x by ring, Real.exp_add]
  have hneg : Real.exp (-3*x) = 1/e := by
    rw [show -3*x = -(3*x) by ring, Real.exp_neg, one_div]
  have hn : 1-1/e ≠ 0 := by
    have : 1/e < 1 := by rwa [div_lt_iff₀ epos, one_mul]
    linarith
  rw [M4Cutoff.beadSlope,M4Cutoff.damp,h₂,hneg]
  change 9*(x*Real.exp (-x))/(1-1/e) = 9*x*(Real.exp (-x)*e)/(e-1)
  field_simp [epos.ne',egt.ne',hn]

theorem F_real_eq (t y a : ℝ) (hw : 0 < a/(1-t)) :
    F.real t y a = M4Cutoff.payoff (1-t) (a/(1-t)) y := by
  simp only [F,K,v,v0,z,L,r,w,slope,bead,ell,Expr.real,mul_one_div]
  rw [M4Cutoff.payoff,M4Cutoff.A,slope_alt _ hw,L_alt (a/(1-t)),L_alt y,
    H_alt (a/(1-t)),H_alt y]
  ring

#print axioms F_real_eq
end PlatypusV2.M4ActualGrid

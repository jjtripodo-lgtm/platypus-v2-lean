module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

/-! Proof development for the named mathematical module.

 -/
namespace PlatypusV2.M4RationalInterpreter

inductive Expr where
  | const (x : ℚ)
  | timeVar | verticalVar | plasticLogVar
  | add (x y : Expr) | neg (x : Expr) | mul (x y : Expr)
  | inv (x : Expr) | exp (x : Expr) | log (x : Expr)

noncomputable def Expr.real (T Y A : ℝ) : Expr → ℝ
  | .const x => x | .timeVar => T | .verticalVar => Y | .plasticLogVar => A
  | .add x y => x.real T Y A + y.real T Y A
  | .neg x => -x.real T Y A
  | .mul x y => x.real T Y A * y.real T Y A
  | .inv x => 1 / x.real T Y A
  | .exp x => Real.exp (x.real T Y A)
  | .log x => Real.log (x.real T Y A)

#print axioms Expr.real
end PlatypusV2.M4RationalInterpreter

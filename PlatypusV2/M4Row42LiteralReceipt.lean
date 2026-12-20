module

public import PlatypusV2.M4Row42LiteralBatch0
public import PlatypusV2.M4Row42LiteralBatch1
public import PlatypusV2.M4Row42LiteralBatch2
public import PlatypusV2.M4Row42LiteralBatch3
public import PlatypusV2.M4Row42LiteralBoundary
public import Mathlib.Tactic.FinCases

@[expose] public section

namespace PlatypusV2.M4Row42LiteralData
open M4RationalInterpreter M4ActualGrid

theorem mid_eval (k : Fin 16) : F.box tMiddle (cellMiddle k) aBox = some (mid k) := by
  fin_cases k
  · exact mid_eval_0
  · exact mid_eval_1
  · exact mid_eval_2
  · exact mid_eval_3
  · exact mid_eval_4
  · exact mid_eval_5
  · exact mid_eval_6
  · exact mid_eval_7
  · exact mid_eval_8
  · exact mid_eval_9
  · exact mid_eval_10
  · exact mid_eval_11
  · exact mid_eval_12
  · exact mid_eval_13
  · exact mid_eval_14
  · exact mid_eval_15

theorem dt_eval (k : Fin 16) : Ft.box tWhole (cell k) aBox = some (dt k) := by
  fin_cases k
  · exact dt_eval_0
  · exact dt_eval_1
  · exact dt_eval_2
  · exact dt_eval_3
  · exact dt_eval_4
  · exact dt_eval_5
  · exact dt_eval_6
  · exact dt_eval_7
  · exact dt_eval_8
  · exact dt_eval_9
  · exact dt_eval_10
  · exact dt_eval_11
  · exact dt_eval_12
  · exact dt_eval_13
  · exact dt_eval_14
  · exact dt_eval_15

theorem dy_eval (k : Fin 16) : Fy.box tWhole (cell k) aBox = some (dy k) := by
  fin_cases k
  · exact dy_eval_0
  · exact dy_eval_1
  · exact dy_eval_2
  · exact dy_eval_3
  · exact dy_eval_4
  · exact dy_eval_5
  · exact dy_eval_6
  · exact dy_eval_7
  · exact dy_eval_8
  · exact dy_eval_9
  · exact dy_eval_10
  · exact dy_eval_11
  · exact dy_eval_12
  · exact dy_eval_13
  · exact dy_eval_14
  · exact dy_eval_15

theorem localCap_le (k : Fin 16) : localCap k ≤ cap := by
  fin_cases k
  · exact localCap_le_0
  · exact localCap_le_1
  · exact localCap_le_2
  · exact localCap_le_3
  · exact localCap_le_4
  · exact localCap_le_5
  · exact localCap_le_6
  · exact localCap_le_7
  · exact localCap_le_8
  · exact localCap_le_9
  · exact localCap_le_10
  · exact localCap_le_11
  · exact localCap_le_12
  · exact localCap_le_13
  · exact localCap_le_14
  · exact localCap_le_15

#print axioms mid_eval
#print axioms dt_eval
#print axioms dy_eval
#print axioms localCap_le
#print axioms zeroMid_eval
#print axioms zeroDt_eval
#print axioms guardRight_eval
#print axioms guardW_eval
#print axioms guard_strict
#print axioms zeroCap_eq
#print axioms cap_nonneg
end PlatypusV2.M4Row42LiteralData

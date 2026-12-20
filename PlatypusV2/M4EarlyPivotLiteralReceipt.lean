module

public import PlatypusV2.M4EarlyPivotLiteralBatch0
public import PlatypusV2.M4EarlyPivotLiteralBatch1
public import PlatypusV2.M4EarlyPivotLiteralBatch2
public import PlatypusV2.M4EarlyPivotLiteralBatch3
public import PlatypusV2.M4EarlyPivotLiteralBatch4
public import Mathlib.Tactic.FinCases

@[expose] public section

namespace PlatypusV2.M4EarlyPivotLiteralData
open M4RationalInterpreter M4ActualGrid

theorem mid_eval (p : Fin 15) : F.box (point (atTime p)) (point (yMiddle p)) aBox = some (mid p) := by
  fin_cases p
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

theorem dy_eval (p : Fin 15) : Fy.box (point (atTime p)) (strip p) aBox = some (dy p) := by
  fin_cases p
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

theorem W_eval (p : Fin 15) : (guardA w).box (point (atTime p)) (point 0) aBox = some (levelW p) := by
  fin_cases p
  · exact W_eval_0
  · exact W_eval_1
  · exact W_eval_2
  · exact W_eval_3
  · exact W_eval_4
  · exact W_eval_5
  · exact W_eval_6
  · exact W_eval_7
  · exact W_eval_8
  · exact W_eval_9
  · exact W_eval_10
  · exact W_eval_11
  · exact W_eval_12
  · exact W_eval_13
  · exact W_eval_14

theorem Lo_eval (p : Fin 15) : (guardA .verticalVar).box (point (atTime p)) (point (strip p).lo) aBox = some (levelLo p) := by
  fin_cases p
  · exact Lo_eval_0
  · exact Lo_eval_1
  · exact Lo_eval_2
  · exact Lo_eval_3
  · exact Lo_eval_4
  · exact Lo_eval_5
  · exact Lo_eval_6
  · exact Lo_eval_7
  · exact Lo_eval_8
  · exact Lo_eval_9
  · exact Lo_eval_10
  · exact Lo_eval_11
  · exact Lo_eval_12
  · exact Lo_eval_13
  · exact Lo_eval_14

theorem Hi_eval (p : Fin 15) : (guardA .verticalVar).box (point (atTime p)) (point (strip p).hi) aBox = some (levelHi p) := by
  fin_cases p
  · exact Hi_eval_0
  · exact Hi_eval_1
  · exact Hi_eval_2
  · exact Hi_eval_3
  · exact Hi_eval_4
  · exact Hi_eval_5
  · exact Hi_eval_6
  · exact Hi_eval_7
  · exact Hi_eval_8
  · exact Hi_eval_9
  · exact Hi_eval_10
  · exact Hi_eval_11
  · exact Hi_eval_12
  · exact Hi_eval_13
  · exact Hi_eval_14

theorem lo_guard (p : Fin 15) : (levelW p).hi ≤ (levelLo p).lo := by
  fin_cases p
  · exact lo_guard_0
  · exact lo_guard_1
  · exact lo_guard_2
  · exact lo_guard_3
  · exact lo_guard_4
  · exact lo_guard_5
  · exact lo_guard_6
  · exact lo_guard_7
  · exact lo_guard_8
  · exact lo_guard_9
  · exact lo_guard_10
  · exact lo_guard_11
  · exact lo_guard_12
  · exact lo_guard_13
  · exact lo_guard_14

theorem hi_guard (p : Fin 15) : (levelHi p).hi < (levelW p).lo := by
  fin_cases p
  · exact hi_guard_0
  · exact hi_guard_1
  · exact hi_guard_2
  · exact hi_guard_3
  · exact hi_guard_4
  · exact hi_guard_5
  · exact hi_guard_6
  · exact hi_guard_7
  · exact hi_guard_8
  · exact hi_guard_9
  · exact hi_guard_10
  · exact hi_guard_11
  · exact hi_guard_12
  · exact hi_guard_13
  · exact hi_guard_14

theorem strip_order (p : Fin 15) : (strip p).lo ≤ (strip p).hi := by
  fin_cases p
  · exact strip_order_0
  · exact strip_order_1
  · exact strip_order_2
  · exact strip_order_3
  · exact strip_order_4
  · exact strip_order_5
  · exact strip_order_6
  · exact strip_order_7
  · exact strip_order_8
  · exact strip_order_9
  · exact strip_order_10
  · exact strip_order_11
  · exact strip_order_12
  · exact strip_order_13
  · exact strip_order_14

theorem strip_start (p : Fin 15) : aBox.hi/(1-atTime p) ≤ (strip p).lo := by
  fin_cases p
  · exact strip_start_0
  · exact strip_start_1
  · exact strip_start_2
  · exact strip_start_3
  · exact strip_start_4
  · exact strip_start_5
  · exact strip_start_6
  · exact strip_start_7
  · exact strip_start_8
  · exact strip_start_9
  · exact strip_start_10
  · exact strip_start_11
  · exact strip_start_12
  · exact strip_start_13
  · exact strip_start_14

theorem strip_width (p : Fin 15) : ((strip p).hi-(strip p).lo)/2 = 1/512 := by
  fin_cases p
  · exact strip_width_0
  · exact strip_width_1
  · exact strip_width_2
  · exact strip_width_3
  · exact strip_width_4
  · exact strip_width_5
  · exact strip_width_6
  · exact strip_width_7
  · exact strip_width_8
  · exact strip_width_9
  · exact strip_width_10
  · exact strip_width_11
  · exact strip_width_12
  · exact strip_width_13
  · exact strip_width_14

theorem cap_eq (p : Fin 15) : computedCap p = cap p := by
  fin_cases p
  · exact cap_eq_0
  · exact cap_eq_1
  · exact cap_eq_2
  · exact cap_eq_3
  · exact cap_eq_4
  · exact cap_eq_5
  · exact cap_eq_6
  · exact cap_eq_7
  · exact cap_eq_8
  · exact cap_eq_9
  · exact cap_eq_10
  · exact cap_eq_11
  · exact cap_eq_12
  · exact cap_eq_13
  · exact cap_eq_14

theorem cap_nonneg (p : Fin 15) : 0 ≤ cap p := by
  fin_cases p
  · exact cap_nonneg_0
  · exact cap_nonneg_1
  · exact cap_nonneg_2
  · exact cap_nonneg_3
  · exact cap_nonneg_4
  · exact cap_nonneg_5
  · exact cap_nonneg_6
  · exact cap_nonneg_7
  · exact cap_nonneg_8
  · exact cap_nonneg_9
  · exact cap_nonneg_10
  · exact cap_nonneg_11
  · exact cap_nonneg_12
  · exact cap_nonneg_13
  · exact cap_nonneg_14

#print axioms mid_eval
#print axioms dy_eval
#print axioms W_eval
#print axioms Lo_eval
#print axioms Hi_eval
#print axioms lo_guard
#print axioms hi_guard
#print axioms strip_order
#print axioms strip_start
#print axioms strip_width
#print axioms cap_eq
#print axioms cap_nonneg
end PlatypusV2.M4EarlyPivotLiteralData

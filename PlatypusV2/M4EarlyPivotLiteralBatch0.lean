module

public import PlatypusV2.M4EarlyPivotLiteralData
public import PlatypusV2.M4RowZeroLiteralPilot

@[expose] public section

namespace PlatypusV2.M4EarlyPivotLiteralData
open M4RationalInterpreter M4ActualGrid

set_option maxHeartbeats 0 in
theorem mid_eval_0 : F.box (point (atTime (0 : Fin 15))) (point (yMiddle (0 : Fin 15))) aBox = some (mid (0 : Fin 15)) := by
  decide +kernel
set_option maxHeartbeats 0 in
theorem dy_eval_0 : Fy.box (point (atTime (0 : Fin 15))) (strip (0 : Fin 15)) aBox = some (dy (0 : Fin 15)) := by
  decide +kernel
set_option maxHeartbeats 0 in
theorem W_eval_0 : (guardA w).box (point (atTime (0 : Fin 15))) (point 0) aBox = some (levelW (0 : Fin 15)) := by
  decide +kernel
set_option maxHeartbeats 0 in
theorem Lo_eval_0 : (guardA .verticalVar).box (point (atTime (0 : Fin 15))) (point (strip (0 : Fin 15)).lo) aBox = some (levelLo (0 : Fin 15)) := by
  decide +kernel
set_option maxHeartbeats 0 in
theorem Hi_eval_0 : (guardA .verticalVar).box (point (atTime (0 : Fin 15))) (point (strip (0 : Fin 15)).hi) aBox = some (levelHi (0 : Fin 15)) := by
  decide +kernel
theorem lo_guard_0 : (levelW (0 : Fin 15)).hi ≤ (levelLo (0 : Fin 15)).lo := by
  decide +kernel
theorem hi_guard_0 : (levelHi (0 : Fin 15)).hi < (levelW (0 : Fin 15)).lo := by
  decide +kernel
theorem strip_order_0 : (strip (0 : Fin 15)).lo ≤ (strip (0 : Fin 15)).hi := by
  decide +kernel
theorem strip_start_0 : aBox.hi/(1-atTime (0 : Fin 15)) ≤ (strip (0 : Fin 15)).lo := by
  decide +kernel
theorem strip_width_0 : ((strip (0 : Fin 15)).hi-(strip (0 : Fin 15)).lo)/2 = 1/512 := by
  decide +kernel
theorem cap_eq_0 : computedCap (0 : Fin 15) = cap (0 : Fin 15) := by
  decide +kernel
theorem cap_nonneg_0 : 0 ≤ cap (0 : Fin 15) := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem mid_eval_1 : F.box (point (atTime (1 : Fin 15))) (point (yMiddle (1 : Fin 15))) aBox = some (mid (1 : Fin 15)) := by
  decide +kernel
set_option maxHeartbeats 0 in
theorem dy_eval_1 : Fy.box (point (atTime (1 : Fin 15))) (strip (1 : Fin 15)) aBox = some (dy (1 : Fin 15)) := by
  decide +kernel
set_option maxHeartbeats 0 in
theorem W_eval_1 : (guardA w).box (point (atTime (1 : Fin 15))) (point 0) aBox = some (levelW (1 : Fin 15)) := by
  decide +kernel
set_option maxHeartbeats 0 in
theorem Lo_eval_1 : (guardA .verticalVar).box (point (atTime (1 : Fin 15))) (point (strip (1 : Fin 15)).lo) aBox = some (levelLo (1 : Fin 15)) := by
  decide +kernel
set_option maxHeartbeats 0 in
theorem Hi_eval_1 : (guardA .verticalVar).box (point (atTime (1 : Fin 15))) (point (strip (1 : Fin 15)).hi) aBox = some (levelHi (1 : Fin 15)) := by
  decide +kernel
theorem lo_guard_1 : (levelW (1 : Fin 15)).hi ≤ (levelLo (1 : Fin 15)).lo := by
  decide +kernel
theorem hi_guard_1 : (levelHi (1 : Fin 15)).hi < (levelW (1 : Fin 15)).lo := by
  decide +kernel
theorem strip_order_1 : (strip (1 : Fin 15)).lo ≤ (strip (1 : Fin 15)).hi := by
  decide +kernel
theorem strip_start_1 : aBox.hi/(1-atTime (1 : Fin 15)) ≤ (strip (1 : Fin 15)).lo := by
  decide +kernel
theorem strip_width_1 : ((strip (1 : Fin 15)).hi-(strip (1 : Fin 15)).lo)/2 = 1/512 := by
  decide +kernel
theorem cap_eq_1 : computedCap (1 : Fin 15) = cap (1 : Fin 15) := by
  decide +kernel
theorem cap_nonneg_1 : 0 ≤ cap (1 : Fin 15) := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem mid_eval_2 : F.box (point (atTime (2 : Fin 15))) (point (yMiddle (2 : Fin 15))) aBox = some (mid (2 : Fin 15)) := by
  decide +kernel
set_option maxHeartbeats 0 in
theorem dy_eval_2 : Fy.box (point (atTime (2 : Fin 15))) (strip (2 : Fin 15)) aBox = some (dy (2 : Fin 15)) := by
  decide +kernel
set_option maxHeartbeats 0 in
theorem W_eval_2 : (guardA w).box (point (atTime (2 : Fin 15))) (point 0) aBox = some (levelW (2 : Fin 15)) := by
  decide +kernel
set_option maxHeartbeats 0 in
theorem Lo_eval_2 : (guardA .verticalVar).box (point (atTime (2 : Fin 15))) (point (strip (2 : Fin 15)).lo) aBox = some (levelLo (2 : Fin 15)) := by
  decide +kernel
set_option maxHeartbeats 0 in
theorem Hi_eval_2 : (guardA .verticalVar).box (point (atTime (2 : Fin 15))) (point (strip (2 : Fin 15)).hi) aBox = some (levelHi (2 : Fin 15)) := by
  decide +kernel
theorem lo_guard_2 : (levelW (2 : Fin 15)).hi ≤ (levelLo (2 : Fin 15)).lo := by
  decide +kernel
theorem hi_guard_2 : (levelHi (2 : Fin 15)).hi < (levelW (2 : Fin 15)).lo := by
  decide +kernel
theorem strip_order_2 : (strip (2 : Fin 15)).lo ≤ (strip (2 : Fin 15)).hi := by
  decide +kernel
theorem strip_start_2 : aBox.hi/(1-atTime (2 : Fin 15)) ≤ (strip (2 : Fin 15)).lo := by
  decide +kernel
theorem strip_width_2 : ((strip (2 : Fin 15)).hi-(strip (2 : Fin 15)).lo)/2 = 1/512 := by
  decide +kernel
theorem cap_eq_2 : computedCap (2 : Fin 15) = cap (2 : Fin 15) := by
  decide +kernel
theorem cap_nonneg_2 : 0 ≤ cap (2 : Fin 15) := by
  decide +kernel

end PlatypusV2.M4EarlyPivotLiteralData

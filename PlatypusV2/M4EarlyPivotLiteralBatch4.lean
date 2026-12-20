module

public import PlatypusV2.M4EarlyPivotLiteralData

@[expose] public section

namespace PlatypusV2.M4EarlyPivotLiteralData
open M4RationalInterpreter M4ActualGrid

set_option maxHeartbeats 0 in
theorem mid_eval_12 : F.box (point (atTime (12 : Fin 15))) (point (yMiddle (12 : Fin 15))) aBox = some (mid (12 : Fin 15)) := by
  decide +kernel
set_option maxHeartbeats 0 in
theorem dy_eval_12 : Fy.box (point (atTime (12 : Fin 15))) (strip (12 : Fin 15)) aBox = some (dy (12 : Fin 15)) := by
  decide +kernel
set_option maxHeartbeats 0 in
theorem W_eval_12 : (guardA w).box (point (atTime (12 : Fin 15))) (point 0) aBox = some (levelW (12 : Fin 15)) := by
  decide +kernel
set_option maxHeartbeats 0 in
theorem Lo_eval_12 : (guardA .verticalVar).box (point (atTime (12 : Fin 15))) (point (strip (12 : Fin 15)).lo) aBox = some (levelLo (12 : Fin 15)) := by
  decide +kernel
set_option maxHeartbeats 0 in
theorem Hi_eval_12 : (guardA .verticalVar).box (point (atTime (12 : Fin 15))) (point (strip (12 : Fin 15)).hi) aBox = some (levelHi (12 : Fin 15)) := by
  decide +kernel
theorem lo_guard_12 : (levelW (12 : Fin 15)).hi ≤ (levelLo (12 : Fin 15)).lo := by
  decide +kernel
theorem hi_guard_12 : (levelHi (12 : Fin 15)).hi < (levelW (12 : Fin 15)).lo := by
  decide +kernel
theorem strip_order_12 : (strip (12 : Fin 15)).lo ≤ (strip (12 : Fin 15)).hi := by
  decide +kernel
theorem strip_start_12 : aBox.hi/(1-atTime (12 : Fin 15)) ≤ (strip (12 : Fin 15)).lo := by
  decide +kernel
theorem strip_width_12 : ((strip (12 : Fin 15)).hi-(strip (12 : Fin 15)).lo)/2 = 1/512 := by
  decide +kernel
theorem cap_eq_12 : computedCap (12 : Fin 15) = cap (12 : Fin 15) := by
  decide +kernel
theorem cap_nonneg_12 : 0 ≤ cap (12 : Fin 15) := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem mid_eval_13 : F.box (point (atTime (13 : Fin 15))) (point (yMiddle (13 : Fin 15))) aBox = some (mid (13 : Fin 15)) := by
  decide +kernel
set_option maxHeartbeats 0 in
theorem dy_eval_13 : Fy.box (point (atTime (13 : Fin 15))) (strip (13 : Fin 15)) aBox = some (dy (13 : Fin 15)) := by
  decide +kernel
set_option maxHeartbeats 0 in
theorem W_eval_13 : (guardA w).box (point (atTime (13 : Fin 15))) (point 0) aBox = some (levelW (13 : Fin 15)) := by
  decide +kernel
set_option maxHeartbeats 0 in
theorem Lo_eval_13 : (guardA .verticalVar).box (point (atTime (13 : Fin 15))) (point (strip (13 : Fin 15)).lo) aBox = some (levelLo (13 : Fin 15)) := by
  decide +kernel
set_option maxHeartbeats 0 in
theorem Hi_eval_13 : (guardA .verticalVar).box (point (atTime (13 : Fin 15))) (point (strip (13 : Fin 15)).hi) aBox = some (levelHi (13 : Fin 15)) := by
  decide +kernel
theorem lo_guard_13 : (levelW (13 : Fin 15)).hi ≤ (levelLo (13 : Fin 15)).lo := by
  decide +kernel
theorem hi_guard_13 : (levelHi (13 : Fin 15)).hi < (levelW (13 : Fin 15)).lo := by
  decide +kernel
theorem strip_order_13 : (strip (13 : Fin 15)).lo ≤ (strip (13 : Fin 15)).hi := by
  decide +kernel
theorem strip_start_13 : aBox.hi/(1-atTime (13 : Fin 15)) ≤ (strip (13 : Fin 15)).lo := by
  decide +kernel
theorem strip_width_13 : ((strip (13 : Fin 15)).hi-(strip (13 : Fin 15)).lo)/2 = 1/512 := by
  decide +kernel
theorem cap_eq_13 : computedCap (13 : Fin 15) = cap (13 : Fin 15) := by
  decide +kernel
theorem cap_nonneg_13 : 0 ≤ cap (13 : Fin 15) := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem mid_eval_14 : F.box (point (atTime (14 : Fin 15))) (point (yMiddle (14 : Fin 15))) aBox = some (mid (14 : Fin 15)) := by
  decide +kernel
set_option maxHeartbeats 0 in
theorem dy_eval_14 : Fy.box (point (atTime (14 : Fin 15))) (strip (14 : Fin 15)) aBox = some (dy (14 : Fin 15)) := by
  decide +kernel
set_option maxHeartbeats 0 in
theorem W_eval_14 : (guardA w).box (point (atTime (14 : Fin 15))) (point 0) aBox = some (levelW (14 : Fin 15)) := by
  decide +kernel
set_option maxHeartbeats 0 in
theorem Lo_eval_14 : (guardA .verticalVar).box (point (atTime (14 : Fin 15))) (point (strip (14 : Fin 15)).lo) aBox = some (levelLo (14 : Fin 15)) := by
  decide +kernel
set_option maxHeartbeats 0 in
theorem Hi_eval_14 : (guardA .verticalVar).box (point (atTime (14 : Fin 15))) (point (strip (14 : Fin 15)).hi) aBox = some (levelHi (14 : Fin 15)) := by
  decide +kernel
theorem lo_guard_14 : (levelW (14 : Fin 15)).hi ≤ (levelLo (14 : Fin 15)).lo := by
  decide +kernel
theorem hi_guard_14 : (levelHi (14 : Fin 15)).hi < (levelW (14 : Fin 15)).lo := by
  decide +kernel
theorem strip_order_14 : (strip (14 : Fin 15)).lo ≤ (strip (14 : Fin 15)).hi := by
  decide +kernel
theorem strip_start_14 : aBox.hi/(1-atTime (14 : Fin 15)) ≤ (strip (14 : Fin 15)).lo := by
  decide +kernel
theorem strip_width_14 : ((strip (14 : Fin 15)).hi-(strip (14 : Fin 15)).lo)/2 = 1/512 := by
  decide +kernel
theorem cap_eq_14 : computedCap (14 : Fin 15) = cap (14 : Fin 15) := by
  decide +kernel
theorem cap_nonneg_14 : 0 ≤ cap (14 : Fin 15) := by
  decide +kernel

end PlatypusV2.M4EarlyPivotLiteralData

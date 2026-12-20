module

public import PlatypusV2.M4EarlyPivotLiteralData

@[expose] public section

namespace PlatypusV2.M4EarlyPivotLiteralData
open M4RationalInterpreter M4ActualGrid

set_option maxHeartbeats 0 in
theorem mid_eval_9 : F.box (point (atTime (9 : Fin 15))) (point (yMiddle (9 : Fin 15))) aBox = some (mid (9 : Fin 15)) := by
  decide +kernel
set_option maxHeartbeats 0 in
theorem dy_eval_9 : Fy.box (point (atTime (9 : Fin 15))) (strip (9 : Fin 15)) aBox = some (dy (9 : Fin 15)) := by
  decide +kernel
set_option maxHeartbeats 0 in
theorem W_eval_9 : (guardA w).box (point (atTime (9 : Fin 15))) (point 0) aBox = some (levelW (9 : Fin 15)) := by
  decide +kernel
set_option maxHeartbeats 0 in
theorem Lo_eval_9 : (guardA .verticalVar).box (point (atTime (9 : Fin 15))) (point (strip (9 : Fin 15)).lo) aBox = some (levelLo (9 : Fin 15)) := by
  decide +kernel
set_option maxHeartbeats 0 in
theorem Hi_eval_9 : (guardA .verticalVar).box (point (atTime (9 : Fin 15))) (point (strip (9 : Fin 15)).hi) aBox = some (levelHi (9 : Fin 15)) := by
  decide +kernel
theorem lo_guard_9 : (levelW (9 : Fin 15)).hi ≤ (levelLo (9 : Fin 15)).lo := by
  decide +kernel
theorem hi_guard_9 : (levelHi (9 : Fin 15)).hi < (levelW (9 : Fin 15)).lo := by
  decide +kernel
theorem strip_order_9 : (strip (9 : Fin 15)).lo ≤ (strip (9 : Fin 15)).hi := by
  decide +kernel
theorem strip_start_9 : aBox.hi/(1-atTime (9 : Fin 15)) ≤ (strip (9 : Fin 15)).lo := by
  decide +kernel
theorem strip_width_9 : ((strip (9 : Fin 15)).hi-(strip (9 : Fin 15)).lo)/2 = 1/512 := by
  decide +kernel
theorem cap_eq_9 : computedCap (9 : Fin 15) = cap (9 : Fin 15) := by
  decide +kernel
theorem cap_nonneg_9 : 0 ≤ cap (9 : Fin 15) := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem mid_eval_10 : F.box (point (atTime (10 : Fin 15))) (point (yMiddle (10 : Fin 15))) aBox = some (mid (10 : Fin 15)) := by
  decide +kernel
set_option maxHeartbeats 0 in
theorem dy_eval_10 : Fy.box (point (atTime (10 : Fin 15))) (strip (10 : Fin 15)) aBox = some (dy (10 : Fin 15)) := by
  decide +kernel
set_option maxHeartbeats 0 in
theorem W_eval_10 : (guardA w).box (point (atTime (10 : Fin 15))) (point 0) aBox = some (levelW (10 : Fin 15)) := by
  decide +kernel
set_option maxHeartbeats 0 in
theorem Lo_eval_10 : (guardA .verticalVar).box (point (atTime (10 : Fin 15))) (point (strip (10 : Fin 15)).lo) aBox = some (levelLo (10 : Fin 15)) := by
  decide +kernel
set_option maxHeartbeats 0 in
theorem Hi_eval_10 : (guardA .verticalVar).box (point (atTime (10 : Fin 15))) (point (strip (10 : Fin 15)).hi) aBox = some (levelHi (10 : Fin 15)) := by
  decide +kernel
theorem lo_guard_10 : (levelW (10 : Fin 15)).hi ≤ (levelLo (10 : Fin 15)).lo := by
  decide +kernel
theorem hi_guard_10 : (levelHi (10 : Fin 15)).hi < (levelW (10 : Fin 15)).lo := by
  decide +kernel
theorem strip_order_10 : (strip (10 : Fin 15)).lo ≤ (strip (10 : Fin 15)).hi := by
  decide +kernel
theorem strip_start_10 : aBox.hi/(1-atTime (10 : Fin 15)) ≤ (strip (10 : Fin 15)).lo := by
  decide +kernel
theorem strip_width_10 : ((strip (10 : Fin 15)).hi-(strip (10 : Fin 15)).lo)/2 = 1/512 := by
  decide +kernel
theorem cap_eq_10 : computedCap (10 : Fin 15) = cap (10 : Fin 15) := by
  decide +kernel
theorem cap_nonneg_10 : 0 ≤ cap (10 : Fin 15) := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem mid_eval_11 : F.box (point (atTime (11 : Fin 15))) (point (yMiddle (11 : Fin 15))) aBox = some (mid (11 : Fin 15)) := by
  decide +kernel
set_option maxHeartbeats 0 in
theorem dy_eval_11 : Fy.box (point (atTime (11 : Fin 15))) (strip (11 : Fin 15)) aBox = some (dy (11 : Fin 15)) := by
  decide +kernel
set_option maxHeartbeats 0 in
theorem W_eval_11 : (guardA w).box (point (atTime (11 : Fin 15))) (point 0) aBox = some (levelW (11 : Fin 15)) := by
  decide +kernel
set_option maxHeartbeats 0 in
theorem Lo_eval_11 : (guardA .verticalVar).box (point (atTime (11 : Fin 15))) (point (strip (11 : Fin 15)).lo) aBox = some (levelLo (11 : Fin 15)) := by
  decide +kernel
set_option maxHeartbeats 0 in
theorem Hi_eval_11 : (guardA .verticalVar).box (point (atTime (11 : Fin 15))) (point (strip (11 : Fin 15)).hi) aBox = some (levelHi (11 : Fin 15)) := by
  decide +kernel
theorem lo_guard_11 : (levelW (11 : Fin 15)).hi ≤ (levelLo (11 : Fin 15)).lo := by
  decide +kernel
theorem hi_guard_11 : (levelHi (11 : Fin 15)).hi < (levelW (11 : Fin 15)).lo := by
  decide +kernel
theorem strip_order_11 : (strip (11 : Fin 15)).lo ≤ (strip (11 : Fin 15)).hi := by
  decide +kernel
theorem strip_start_11 : aBox.hi/(1-atTime (11 : Fin 15)) ≤ (strip (11 : Fin 15)).lo := by
  decide +kernel
theorem strip_width_11 : ((strip (11 : Fin 15)).hi-(strip (11 : Fin 15)).lo)/2 = 1/512 := by
  decide +kernel
theorem cap_eq_11 : computedCap (11 : Fin 15) = cap (11 : Fin 15) := by
  decide +kernel
theorem cap_nonneg_11 : 0 ≤ cap (11 : Fin 15) := by
  decide +kernel

end PlatypusV2.M4EarlyPivotLiteralData

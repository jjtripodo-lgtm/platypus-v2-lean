module

public import PlatypusV2.M4EarlyPivotLiteralData

@[expose] public section

namespace PlatypusV2.M4EarlyPivotLiteralData
open M4RationalInterpreter M4ActualGrid

set_option maxHeartbeats 0 in
theorem mid_eval_3 : F.box (point (atTime (3 : Fin 15))) (point (yMiddle (3 : Fin 15))) aBox = some (mid (3 : Fin 15)) := by
  decide +kernel
set_option maxHeartbeats 0 in
theorem dy_eval_3 : Fy.box (point (atTime (3 : Fin 15))) (strip (3 : Fin 15)) aBox = some (dy (3 : Fin 15)) := by
  decide +kernel
set_option maxHeartbeats 0 in
theorem W_eval_3 : (guardA w).box (point (atTime (3 : Fin 15))) (point 0) aBox = some (levelW (3 : Fin 15)) := by
  decide +kernel
set_option maxHeartbeats 0 in
theorem Lo_eval_3 : (guardA .verticalVar).box (point (atTime (3 : Fin 15))) (point (strip (3 : Fin 15)).lo) aBox = some (levelLo (3 : Fin 15)) := by
  decide +kernel
set_option maxHeartbeats 0 in
theorem Hi_eval_3 : (guardA .verticalVar).box (point (atTime (3 : Fin 15))) (point (strip (3 : Fin 15)).hi) aBox = some (levelHi (3 : Fin 15)) := by
  decide +kernel
theorem lo_guard_3 : (levelW (3 : Fin 15)).hi ≤ (levelLo (3 : Fin 15)).lo := by
  decide +kernel
theorem hi_guard_3 : (levelHi (3 : Fin 15)).hi < (levelW (3 : Fin 15)).lo := by
  decide +kernel
theorem strip_order_3 : (strip (3 : Fin 15)).lo ≤ (strip (3 : Fin 15)).hi := by
  decide +kernel
theorem strip_start_3 : aBox.hi/(1-atTime (3 : Fin 15)) ≤ (strip (3 : Fin 15)).lo := by
  decide +kernel
theorem strip_width_3 : ((strip (3 : Fin 15)).hi-(strip (3 : Fin 15)).lo)/2 = 1/512 := by
  decide +kernel
theorem cap_eq_3 : computedCap (3 : Fin 15) = cap (3 : Fin 15) := by
  decide +kernel
theorem cap_nonneg_3 : 0 ≤ cap (3 : Fin 15) := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem mid_eval_4 : F.box (point (atTime (4 : Fin 15))) (point (yMiddle (4 : Fin 15))) aBox = some (mid (4 : Fin 15)) := by
  decide +kernel
set_option maxHeartbeats 0 in
theorem dy_eval_4 : Fy.box (point (atTime (4 : Fin 15))) (strip (4 : Fin 15)) aBox = some (dy (4 : Fin 15)) := by
  decide +kernel
set_option maxHeartbeats 0 in
theorem W_eval_4 : (guardA w).box (point (atTime (4 : Fin 15))) (point 0) aBox = some (levelW (4 : Fin 15)) := by
  decide +kernel
set_option maxHeartbeats 0 in
theorem Lo_eval_4 : (guardA .verticalVar).box (point (atTime (4 : Fin 15))) (point (strip (4 : Fin 15)).lo) aBox = some (levelLo (4 : Fin 15)) := by
  decide +kernel
set_option maxHeartbeats 0 in
theorem Hi_eval_4 : (guardA .verticalVar).box (point (atTime (4 : Fin 15))) (point (strip (4 : Fin 15)).hi) aBox = some (levelHi (4 : Fin 15)) := by
  decide +kernel
theorem lo_guard_4 : (levelW (4 : Fin 15)).hi ≤ (levelLo (4 : Fin 15)).lo := by
  decide +kernel
theorem hi_guard_4 : (levelHi (4 : Fin 15)).hi < (levelW (4 : Fin 15)).lo := by
  decide +kernel
theorem strip_order_4 : (strip (4 : Fin 15)).lo ≤ (strip (4 : Fin 15)).hi := by
  decide +kernel
theorem strip_start_4 : aBox.hi/(1-atTime (4 : Fin 15)) ≤ (strip (4 : Fin 15)).lo := by
  decide +kernel
theorem strip_width_4 : ((strip (4 : Fin 15)).hi-(strip (4 : Fin 15)).lo)/2 = 1/512 := by
  decide +kernel
theorem cap_eq_4 : computedCap (4 : Fin 15) = cap (4 : Fin 15) := by
  decide +kernel
theorem cap_nonneg_4 : 0 ≤ cap (4 : Fin 15) := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem mid_eval_5 : F.box (point (atTime (5 : Fin 15))) (point (yMiddle (5 : Fin 15))) aBox = some (mid (5 : Fin 15)) := by
  decide +kernel
set_option maxHeartbeats 0 in
theorem dy_eval_5 : Fy.box (point (atTime (5 : Fin 15))) (strip (5 : Fin 15)) aBox = some (dy (5 : Fin 15)) := by
  decide +kernel
set_option maxHeartbeats 0 in
theorem W_eval_5 : (guardA w).box (point (atTime (5 : Fin 15))) (point 0) aBox = some (levelW (5 : Fin 15)) := by
  decide +kernel
set_option maxHeartbeats 0 in
theorem Lo_eval_5 : (guardA .verticalVar).box (point (atTime (5 : Fin 15))) (point (strip (5 : Fin 15)).lo) aBox = some (levelLo (5 : Fin 15)) := by
  decide +kernel
set_option maxHeartbeats 0 in
theorem Hi_eval_5 : (guardA .verticalVar).box (point (atTime (5 : Fin 15))) (point (strip (5 : Fin 15)).hi) aBox = some (levelHi (5 : Fin 15)) := by
  decide +kernel
theorem lo_guard_5 : (levelW (5 : Fin 15)).hi ≤ (levelLo (5 : Fin 15)).lo := by
  decide +kernel
theorem hi_guard_5 : (levelHi (5 : Fin 15)).hi < (levelW (5 : Fin 15)).lo := by
  decide +kernel
theorem strip_order_5 : (strip (5 : Fin 15)).lo ≤ (strip (5 : Fin 15)).hi := by
  decide +kernel
theorem strip_start_5 : aBox.hi/(1-atTime (5 : Fin 15)) ≤ (strip (5 : Fin 15)).lo := by
  decide +kernel
theorem strip_width_5 : ((strip (5 : Fin 15)).hi-(strip (5 : Fin 15)).lo)/2 = 1/512 := by
  decide +kernel
theorem cap_eq_5 : computedCap (5 : Fin 15) = cap (5 : Fin 15) := by
  decide +kernel
theorem cap_nonneg_5 : 0 ≤ cap (5 : Fin 15) := by
  decide +kernel

end PlatypusV2.M4EarlyPivotLiteralData

module

public import PlatypusV2.M4EarlyPivotLiteralData

@[expose] public section

namespace PlatypusV2.M4EarlyPivotLiteralData
open M4RationalInterpreter M4ActualGrid

set_option maxHeartbeats 0 in
theorem mid_eval_6 : F.box (point (atTime (6 : Fin 15))) (point (yMiddle (6 : Fin 15))) aBox = some (mid (6 : Fin 15)) := by
  decide +kernel
set_option maxHeartbeats 0 in
theorem dy_eval_6 : Fy.box (point (atTime (6 : Fin 15))) (strip (6 : Fin 15)) aBox = some (dy (6 : Fin 15)) := by
  decide +kernel
set_option maxHeartbeats 0 in
theorem W_eval_6 : (guardA w).box (point (atTime (6 : Fin 15))) (point 0) aBox = some (levelW (6 : Fin 15)) := by
  decide +kernel
set_option maxHeartbeats 0 in
theorem Lo_eval_6 : (guardA .verticalVar).box (point (atTime (6 : Fin 15))) (point (strip (6 : Fin 15)).lo) aBox = some (levelLo (6 : Fin 15)) := by
  decide +kernel
set_option maxHeartbeats 0 in
theorem Hi_eval_6 : (guardA .verticalVar).box (point (atTime (6 : Fin 15))) (point (strip (6 : Fin 15)).hi) aBox = some (levelHi (6 : Fin 15)) := by
  decide +kernel
theorem lo_guard_6 : (levelW (6 : Fin 15)).hi ≤ (levelLo (6 : Fin 15)).lo := by
  decide +kernel
theorem hi_guard_6 : (levelHi (6 : Fin 15)).hi < (levelW (6 : Fin 15)).lo := by
  decide +kernel
theorem strip_order_6 : (strip (6 : Fin 15)).lo ≤ (strip (6 : Fin 15)).hi := by
  decide +kernel
theorem strip_start_6 : aBox.hi/(1-atTime (6 : Fin 15)) ≤ (strip (6 : Fin 15)).lo := by
  decide +kernel
theorem strip_width_6 : ((strip (6 : Fin 15)).hi-(strip (6 : Fin 15)).lo)/2 = 1/512 := by
  decide +kernel
theorem cap_eq_6 : computedCap (6 : Fin 15) = cap (6 : Fin 15) := by
  decide +kernel
theorem cap_nonneg_6 : 0 ≤ cap (6 : Fin 15) := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem mid_eval_7 : F.box (point (atTime (7 : Fin 15))) (point (yMiddle (7 : Fin 15))) aBox = some (mid (7 : Fin 15)) := by
  decide +kernel
set_option maxHeartbeats 0 in
theorem dy_eval_7 : Fy.box (point (atTime (7 : Fin 15))) (strip (7 : Fin 15)) aBox = some (dy (7 : Fin 15)) := by
  decide +kernel
set_option maxHeartbeats 0 in
theorem W_eval_7 : (guardA w).box (point (atTime (7 : Fin 15))) (point 0) aBox = some (levelW (7 : Fin 15)) := by
  decide +kernel
set_option maxHeartbeats 0 in
theorem Lo_eval_7 : (guardA .verticalVar).box (point (atTime (7 : Fin 15))) (point (strip (7 : Fin 15)).lo) aBox = some (levelLo (7 : Fin 15)) := by
  decide +kernel
set_option maxHeartbeats 0 in
theorem Hi_eval_7 : (guardA .verticalVar).box (point (atTime (7 : Fin 15))) (point (strip (7 : Fin 15)).hi) aBox = some (levelHi (7 : Fin 15)) := by
  decide +kernel
theorem lo_guard_7 : (levelW (7 : Fin 15)).hi ≤ (levelLo (7 : Fin 15)).lo := by
  decide +kernel
theorem hi_guard_7 : (levelHi (7 : Fin 15)).hi < (levelW (7 : Fin 15)).lo := by
  decide +kernel
theorem strip_order_7 : (strip (7 : Fin 15)).lo ≤ (strip (7 : Fin 15)).hi := by
  decide +kernel
theorem strip_start_7 : aBox.hi/(1-atTime (7 : Fin 15)) ≤ (strip (7 : Fin 15)).lo := by
  decide +kernel
theorem strip_width_7 : ((strip (7 : Fin 15)).hi-(strip (7 : Fin 15)).lo)/2 = 1/512 := by
  decide +kernel
theorem cap_eq_7 : computedCap (7 : Fin 15) = cap (7 : Fin 15) := by
  decide +kernel
theorem cap_nonneg_7 : 0 ≤ cap (7 : Fin 15) := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem mid_eval_8 : F.box (point (atTime (8 : Fin 15))) (point (yMiddle (8 : Fin 15))) aBox = some (mid (8 : Fin 15)) := by
  decide +kernel
set_option maxHeartbeats 0 in
theorem dy_eval_8 : Fy.box (point (atTime (8 : Fin 15))) (strip (8 : Fin 15)) aBox = some (dy (8 : Fin 15)) := by
  decide +kernel
set_option maxHeartbeats 0 in
theorem W_eval_8 : (guardA w).box (point (atTime (8 : Fin 15))) (point 0) aBox = some (levelW (8 : Fin 15)) := by
  decide +kernel
set_option maxHeartbeats 0 in
theorem Lo_eval_8 : (guardA .verticalVar).box (point (atTime (8 : Fin 15))) (point (strip (8 : Fin 15)).lo) aBox = some (levelLo (8 : Fin 15)) := by
  decide +kernel
set_option maxHeartbeats 0 in
theorem Hi_eval_8 : (guardA .verticalVar).box (point (atTime (8 : Fin 15))) (point (strip (8 : Fin 15)).hi) aBox = some (levelHi (8 : Fin 15)) := by
  decide +kernel
theorem lo_guard_8 : (levelW (8 : Fin 15)).hi ≤ (levelLo (8 : Fin 15)).lo := by
  decide +kernel
theorem hi_guard_8 : (levelHi (8 : Fin 15)).hi < (levelW (8 : Fin 15)).lo := by
  decide +kernel
theorem strip_order_8 : (strip (8 : Fin 15)).lo ≤ (strip (8 : Fin 15)).hi := by
  decide +kernel
theorem strip_start_8 : aBox.hi/(1-atTime (8 : Fin 15)) ≤ (strip (8 : Fin 15)).lo := by
  decide +kernel
theorem strip_width_8 : ((strip (8 : Fin 15)).hi-(strip (8 : Fin 15)).lo)/2 = 1/512 := by
  decide +kernel
theorem cap_eq_8 : computedCap (8 : Fin 15) = cap (8 : Fin 15) := by
  decide +kernel
theorem cap_nonneg_8 : 0 ≤ cap (8 : Fin 15) := by
  decide +kernel

end PlatypusV2.M4EarlyPivotLiteralData

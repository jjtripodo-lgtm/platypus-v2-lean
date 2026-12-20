module

public import PlatypusV2.M4Row42LiteralData

@[expose] public section

namespace PlatypusV2.M4Row42LiteralData
open M4RationalInterpreter M4ActualGrid

set_option maxHeartbeats 0 in
theorem mid_eval_4 : F.box tMiddle (cellMiddle (4 : Fin 16)) aBox = some (mid (4 : Fin 16)) := by decide +kernel
set_option maxHeartbeats 0 in
theorem dt_eval_4 : Ft.box tWhole (cell (4 : Fin 16)) aBox = some (dt (4 : Fin 16)) := by decide +kernel
set_option maxHeartbeats 0 in
theorem dy_eval_4 : Fy.box tWhole (cell (4 : Fin 16)) aBox = some (dy (4 : Fin 16)) := by decide +kernel
theorem localCap_eq_4 : localCap (4 : Fin 16) = 79957288285734769/51200000000000000000 := by decide +kernel
theorem localCap_le_4 : localCap (4 : Fin 16) ≤ cap := by decide +kernel

set_option maxHeartbeats 0 in
theorem mid_eval_5 : F.box tMiddle (cellMiddle (5 : Fin 16)) aBox = some (mid (5 : Fin 16)) := by decide +kernel
set_option maxHeartbeats 0 in
theorem dt_eval_5 : Ft.box tWhole (cell (5 : Fin 16)) aBox = some (dt (5 : Fin 16)) := by decide +kernel
set_option maxHeartbeats 0 in
theorem dy_eval_5 : Fy.box tWhole (cell (5 : Fin 16)) aBox = some (dy (5 : Fin 16)) := by decide +kernel
theorem localCap_eq_5 : localCap (5 : Fin 16) = 796693475664996261/512000000000000000000 := by decide +kernel
theorem localCap_le_5 : localCap (5 : Fin 16) ≤ cap := by decide +kernel

set_option maxHeartbeats 0 in
theorem mid_eval_6 : F.box tMiddle (cellMiddle (6 : Fin 16)) aBox = some (mid (6 : Fin 16)) := by decide +kernel
set_option maxHeartbeats 0 in
theorem dt_eval_6 : Ft.box tWhole (cell (6 : Fin 16)) aBox = some (dt (6 : Fin 16)) := by decide +kernel
set_option maxHeartbeats 0 in
theorem dy_eval_6 : Fy.box tWhole (cell (6 : Fin 16)) aBox = some (dy (6 : Fin 16)) := by decide +kernel
theorem localCap_eq_6 : localCap (6 : Fin 16) = 157404933498815923/102400000000000000000 := by decide +kernel
theorem localCap_le_6 : localCap (6 : Fin 16) ≤ cap := by decide +kernel

set_option maxHeartbeats 0 in
theorem mid_eval_7 : F.box tMiddle (cellMiddle (7 : Fin 16)) aBox = some (mid (7 : Fin 16)) := by decide +kernel
set_option maxHeartbeats 0 in
theorem dt_eval_7 : Ft.box tWhole (cell (7 : Fin 16)) aBox = some (dt (7 : Fin 16)) := by decide +kernel
set_option maxHeartbeats 0 in
theorem dy_eval_7 : Fy.box tWhole (cell (7 : Fin 16)) aBox = some (dy (7 : Fin 16)) := by decide +kernel
theorem localCap_eq_7 : localCap (7 : Fin 16) = 767876573019431427/512000000000000000000 := by decide +kernel
theorem localCap_le_7 : localCap (7 : Fin 16) ≤ cap := by decide +kernel

end PlatypusV2.M4Row42LiteralData

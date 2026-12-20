module

public import PlatypusV2.M4Row42LiteralData

@[expose] public section

namespace PlatypusV2.M4Row42LiteralData
open M4RationalInterpreter M4ActualGrid

set_option maxHeartbeats 0 in
theorem mid_eval_0 : F.box tMiddle (cellMiddle (0 : Fin 16)) aBox = some (mid (0 : Fin 16)) := by decide +kernel
set_option maxHeartbeats 0 in
theorem dt_eval_0 : Ft.box tWhole (cell (0 : Fin 16)) aBox = some (dt (0 : Fin 16)) := by decide +kernel
set_option maxHeartbeats 0 in
theorem dy_eval_0 : Fy.box tWhole (cell (0 : Fin 16)) aBox = some (dy (0 : Fin 16)) := by decide +kernel
theorem localCap_eq_0 : localCap (0 : Fin 16) = 387687162468643899/256000000000000000000 := by decide +kernel
theorem localCap_le_0 : localCap (0 : Fin 16) ≤ cap := by decide +kernel

set_option maxHeartbeats 0 in
theorem mid_eval_1 : F.box tMiddle (cellMiddle (1 : Fin 16)) aBox = some (mid (1 : Fin 16)) := by decide +kernel
set_option maxHeartbeats 0 in
theorem dt_eval_1 : Ft.box tWhole (cell (1 : Fin 16)) aBox = some (dt (1 : Fin 16)) := by decide +kernel
set_option maxHeartbeats 0 in
theorem dy_eval_1 : Fy.box tWhole (cell (1 : Fin 16)) aBox = some (dy (1 : Fin 16)) := by decide +kernel
theorem localCap_eq_1 : localCap (1 : Fin 16) = 195929649119675731/128000000000000000000 := by decide +kernel
theorem localCap_le_1 : localCap (1 : Fin 16) ≤ cap := by decide +kernel

set_option maxHeartbeats 0 in
theorem mid_eval_2 : F.box tMiddle (cellMiddle (2 : Fin 16)) aBox = some (mid (2 : Fin 16)) := by decide +kernel
set_option maxHeartbeats 0 in
theorem dt_eval_2 : Ft.box tWhole (cell (2 : Fin 16)) aBox = some (dt (2 : Fin 16)) := by decide +kernel
set_option maxHeartbeats 0 in
theorem dy_eval_2 : Fy.box tWhole (cell (2 : Fin 16)) aBox = some (dy (2 : Fin 16)) := by decide +kernel
theorem localCap_eq_2 : localCap (2 : Fin 16) = 395892391537216259/256000000000000000000 := by decide +kernel
theorem localCap_le_2 : localCap (2 : Fin 16) ≤ cap := by decide +kernel

set_option maxHeartbeats 0 in
theorem mid_eval_3 : F.box tMiddle (cellMiddle (3 : Fin 16)) aBox = some (mid (3 : Fin 16)) := by decide +kernel
set_option maxHeartbeats 0 in
theorem dt_eval_3 : Ft.box tWhole (cell (3 : Fin 16)) aBox = some (dt (3 : Fin 16)) := by decide +kernel
set_option maxHeartbeats 0 in
theorem dy_eval_3 : Fy.box tWhole (cell (3 : Fin 16)) aBox = some (dy (3 : Fin 16)) := by decide +kernel
theorem localCap_eq_3 : localCap (3 : Fin 16) = 199428130999084483/128000000000000000000 := by decide +kernel
theorem localCap_le_3 : localCap (3 : Fin 16) ≤ cap := by decide +kernel

end PlatypusV2.M4Row42LiteralData

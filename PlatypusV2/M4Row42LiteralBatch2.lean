module

public import PlatypusV2.M4Row42LiteralData

@[expose] public section

namespace PlatypusV2.M4Row42LiteralData
open M4RationalInterpreter M4ActualGrid

set_option maxHeartbeats 0 in
theorem mid_eval_8 : F.box tMiddle (cellMiddle (8 : Fin 16)) aBox = some (mid (8 : Fin 16)) := by decide +kernel
set_option maxHeartbeats 0 in
theorem dt_eval_8 : Ft.box tWhole (cell (8 : Fin 16)) aBox = some (dt (8 : Fin 16)) := by decide +kernel
set_option maxHeartbeats 0 in
theorem dy_eval_8 : Fy.box tWhole (cell (8 : Fin 16)) aBox = some (dy (8 : Fin 16)) := by decide +kernel
theorem localCap_eq_8 : localCap (8 : Fin 16) = 368630503391177871/256000000000000000000 := by decide +kernel
theorem localCap_le_8 : localCap (8 : Fin 16) ≤ cap := by decide +kernel

set_option maxHeartbeats 0 in
theorem mid_eval_9 : F.box tMiddle (cellMiddle (9 : Fin 16)) aBox = some (mid (9 : Fin 16)) := by decide +kernel
set_option maxHeartbeats 0 in
theorem dt_eval_9 : Ft.box tWhole (cell (9 : Fin 16)) aBox = some (dt (9 : Fin 16)) := by decide +kernel
set_option maxHeartbeats 0 in
theorem dy_eval_9 : Fy.box tWhole (cell (9 : Fin 16)) aBox = some (dy (9 : Fin 16)) := by decide +kernel
theorem localCap_eq_9 : localCap (9 : Fin 16) = 693212888658732519/512000000000000000000 := by decide +kernel
theorem localCap_le_9 : localCap (9 : Fin 16) ≤ cap := by decide +kernel

set_option maxHeartbeats 0 in
theorem mid_eval_10 : F.box tMiddle (cellMiddle (10 : Fin 16)) aBox = some (mid (10 : Fin 16)) := by decide +kernel
set_option maxHeartbeats 0 in
theorem dt_eval_10 : Ft.box tWhole (cell (10 : Fin 16)) aBox = some (dt (10 : Fin 16)) := by decide +kernel
set_option maxHeartbeats 0 in
theorem dy_eval_10 : Fy.box tWhole (cell (10 : Fin 16)) aBox = some (dy (10 : Fin 16)) := by decide +kernel
theorem localCap_eq_10 : localCap (10 : Fin 16) = 316903154104805267/256000000000000000000 := by decide +kernel
theorem localCap_le_10 : localCap (10 : Fin 16) ≤ cap := by decide +kernel

set_option maxHeartbeats 0 in
theorem mid_eval_11 : F.box tMiddle (cellMiddle (11 : Fin 16)) aBox = some (mid (11 : Fin 16)) := by decide +kernel
set_option maxHeartbeats 0 in
theorem dt_eval_11 : Ft.box tWhole (cell (11 : Fin 16)) aBox = some (dt (11 : Fin 16)) := by decide +kernel
set_option maxHeartbeats 0 in
theorem dy_eval_11 : Fy.box tWhole (cell (11 : Fin 16)) aBox = some (dy (11 : Fin 16)) := by decide +kernel
theorem localCap_eq_11 : localCap (11 : Fin 16) = 278584703328767659/256000000000000000000 := by decide +kernel
theorem localCap_le_11 : localCap (11 : Fin 16) ≤ cap := by decide +kernel

end PlatypusV2.M4Row42LiteralData

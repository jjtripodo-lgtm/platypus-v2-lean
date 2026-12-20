module

public import PlatypusV2.M4Row42LiteralData

@[expose] public section

namespace PlatypusV2.M4Row42LiteralData
open M4RationalInterpreter M4ActualGrid

set_option maxHeartbeats 0 in
theorem zeroMid_eval : F.box tMiddle ⟨0,0⟩ aBox = some zeroMid := by decide +kernel
set_option maxHeartbeats 0 in
theorem zeroDt_eval : Ft.box tWhole ⟨0,0⟩ aBox = some zeroDt := by decide +kernel
set_option maxHeartbeats 0 in
theorem guardRight_eval : (guardA .verticalVar).box tWhole ⟨11/16,11/16⟩ aBox = some guardRight := by decide +kernel
set_option maxHeartbeats 0 in
theorem guardW_eval : (guardA w).box tWhole ⟨0,0⟩ aBox = some guardW := by decide +kernel
theorem guard_gap_eq : guardW.lo - guardRight.hi = 3409919725221689/125000000000000000 := by decide +kernel
theorem guard_strict : guardRight.hi < guardW.lo := by decide +kernel
theorem zeroCap_eq : zeroCap = cap := by decide +kernel
theorem cap_nonneg : 0 ≤ cap := by decide +kernel
end PlatypusV2.M4Row42LiteralData

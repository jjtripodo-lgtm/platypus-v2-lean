module

public import PlatypusV2.M4EarlyBoundaryLiteralData

@[expose] public section

namespace PlatypusV2.M4EarlyBoundaryLiterals
open M4RationalInterpreter M4ActualGrid

set_option maxHeartbeats 0 in
theorem mid30_eval :
    F.box (tMiddle (⟨30, by decide⟩ : Fin 42)) zeroBox rootBox = some (mid (⟨30, by decide⟩ : Fin 42)) := by decide +kernel
set_option maxHeartbeats 0 in
theorem dt30_eval :
    Ft.box (tWhole (⟨30, by decide⟩ : Fin 42)) zeroBox rootBox = some (dt (⟨30, by decide⟩ : Fin 42)) := by decide +kernel

set_option maxHeartbeats 0 in
theorem mid31_eval :
    F.box (tMiddle (⟨31, by decide⟩ : Fin 42)) zeroBox rootBox = some (mid (⟨31, by decide⟩ : Fin 42)) := by decide +kernel
set_option maxHeartbeats 0 in
theorem dt31_eval :
    Ft.box (tWhole (⟨31, by decide⟩ : Fin 42)) zeroBox rootBox = some (dt (⟨31, by decide⟩ : Fin 42)) := by decide +kernel

set_option maxHeartbeats 0 in
theorem mid32_eval :
    F.box (tMiddle (⟨32, by decide⟩ : Fin 42)) zeroBox rootBox = some (mid (⟨32, by decide⟩ : Fin 42)) := by decide +kernel
set_option maxHeartbeats 0 in
theorem dt32_eval :
    Ft.box (tWhole (⟨32, by decide⟩ : Fin 42)) zeroBox rootBox = some (dt (⟨32, by decide⟩ : Fin 42)) := by decide +kernel

set_option maxHeartbeats 0 in
theorem mid33_eval :
    F.box (tMiddle (⟨33, by decide⟩ : Fin 42)) zeroBox rootBox = some (mid (⟨33, by decide⟩ : Fin 42)) := by decide +kernel
set_option maxHeartbeats 0 in
theorem dt33_eval :
    Ft.box (tWhole (⟨33, by decide⟩ : Fin 42)) zeroBox rootBox = some (dt (⟨33, by decide⟩ : Fin 42)) := by decide +kernel

set_option maxHeartbeats 0 in
theorem mid34_eval :
    F.box (tMiddle (⟨34, by decide⟩ : Fin 42)) zeroBox rootBox = some (mid (⟨34, by decide⟩ : Fin 42)) := by decide +kernel
set_option maxHeartbeats 0 in
theorem dt34_eval :
    Ft.box (tWhole (⟨34, by decide⟩ : Fin 42)) zeroBox rootBox = some (dt (⟨34, by decide⟩ : Fin 42)) := by decide +kernel

set_option maxHeartbeats 0 in
theorem mid35_eval :
    F.box (tMiddle (⟨35, by decide⟩ : Fin 42)) zeroBox rootBox = some (mid (⟨35, by decide⟩ : Fin 42)) := by decide +kernel
set_option maxHeartbeats 0 in
theorem dt35_eval :
    Ft.box (tWhole (⟨35, by decide⟩ : Fin 42)) zeroBox rootBox = some (dt (⟨35, by decide⟩ : Fin 42)) := by decide +kernel

end PlatypusV2.M4EarlyBoundaryLiterals

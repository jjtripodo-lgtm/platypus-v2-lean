module

public import PlatypusV2.M4EarlyBoundaryLiteralData

@[expose] public section

namespace PlatypusV2.M4EarlyBoundaryLiterals
open M4RationalInterpreter M4ActualGrid

set_option maxHeartbeats 0 in
theorem mid24_eval :
    F.box (tMiddle (⟨24, by decide⟩ : Fin 42)) zeroBox rootBox = some (mid (⟨24, by decide⟩ : Fin 42)) := by decide +kernel
set_option maxHeartbeats 0 in
theorem dt24_eval :
    Ft.box (tWhole (⟨24, by decide⟩ : Fin 42)) zeroBox rootBox = some (dt (⟨24, by decide⟩ : Fin 42)) := by decide +kernel

set_option maxHeartbeats 0 in
theorem mid25_eval :
    F.box (tMiddle (⟨25, by decide⟩ : Fin 42)) zeroBox rootBox = some (mid (⟨25, by decide⟩ : Fin 42)) := by decide +kernel
set_option maxHeartbeats 0 in
theorem dt25_eval :
    Ft.box (tWhole (⟨25, by decide⟩ : Fin 42)) zeroBox rootBox = some (dt (⟨25, by decide⟩ : Fin 42)) := by decide +kernel

set_option maxHeartbeats 0 in
theorem mid26_eval :
    F.box (tMiddle (⟨26, by decide⟩ : Fin 42)) zeroBox rootBox = some (mid (⟨26, by decide⟩ : Fin 42)) := by decide +kernel
set_option maxHeartbeats 0 in
theorem dt26_eval :
    Ft.box (tWhole (⟨26, by decide⟩ : Fin 42)) zeroBox rootBox = some (dt (⟨26, by decide⟩ : Fin 42)) := by decide +kernel

set_option maxHeartbeats 0 in
theorem mid27_eval :
    F.box (tMiddle (⟨27, by decide⟩ : Fin 42)) zeroBox rootBox = some (mid (⟨27, by decide⟩ : Fin 42)) := by decide +kernel
set_option maxHeartbeats 0 in
theorem dt27_eval :
    Ft.box (tWhole (⟨27, by decide⟩ : Fin 42)) zeroBox rootBox = some (dt (⟨27, by decide⟩ : Fin 42)) := by decide +kernel

set_option maxHeartbeats 0 in
theorem mid28_eval :
    F.box (tMiddle (⟨28, by decide⟩ : Fin 42)) zeroBox rootBox = some (mid (⟨28, by decide⟩ : Fin 42)) := by decide +kernel
set_option maxHeartbeats 0 in
theorem dt28_eval :
    Ft.box (tWhole (⟨28, by decide⟩ : Fin 42)) zeroBox rootBox = some (dt (⟨28, by decide⟩ : Fin 42)) := by decide +kernel

set_option maxHeartbeats 0 in
theorem mid29_eval :
    F.box (tMiddle (⟨29, by decide⟩ : Fin 42)) zeroBox rootBox = some (mid (⟨29, by decide⟩ : Fin 42)) := by decide +kernel
set_option maxHeartbeats 0 in
theorem dt29_eval :
    Ft.box (tWhole (⟨29, by decide⟩ : Fin 42)) zeroBox rootBox = some (dt (⟨29, by decide⟩ : Fin 42)) := by decide +kernel

end PlatypusV2.M4EarlyBoundaryLiterals

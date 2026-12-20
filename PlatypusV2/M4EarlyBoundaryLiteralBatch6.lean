module

public import PlatypusV2.M4EarlyBoundaryLiteralData

@[expose] public section

namespace PlatypusV2.M4EarlyBoundaryLiterals
open M4RationalInterpreter M4ActualGrid

set_option maxHeartbeats 0 in
theorem mid36_eval :
    F.box (tMiddle (⟨36, by decide⟩ : Fin 42)) zeroBox rootBox = some (mid (⟨36, by decide⟩ : Fin 42)) := by decide +kernel
set_option maxHeartbeats 0 in
theorem dt36_eval :
    Ft.box (tWhole (⟨36, by decide⟩ : Fin 42)) zeroBox rootBox = some (dt (⟨36, by decide⟩ : Fin 42)) := by decide +kernel

set_option maxHeartbeats 0 in
theorem mid37_eval :
    F.box (tMiddle (⟨37, by decide⟩ : Fin 42)) zeroBox rootBox = some (mid (⟨37, by decide⟩ : Fin 42)) := by decide +kernel
set_option maxHeartbeats 0 in
theorem dt37_eval :
    Ft.box (tWhole (⟨37, by decide⟩ : Fin 42)) zeroBox rootBox = some (dt (⟨37, by decide⟩ : Fin 42)) := by decide +kernel

set_option maxHeartbeats 0 in
theorem mid38_eval :
    F.box (tMiddle (⟨38, by decide⟩ : Fin 42)) zeroBox rootBox = some (mid (⟨38, by decide⟩ : Fin 42)) := by decide +kernel
set_option maxHeartbeats 0 in
theorem dt38_eval :
    Ft.box (tWhole (⟨38, by decide⟩ : Fin 42)) zeroBox rootBox = some (dt (⟨38, by decide⟩ : Fin 42)) := by decide +kernel

set_option maxHeartbeats 0 in
theorem mid39_eval :
    F.box (tMiddle (⟨39, by decide⟩ : Fin 42)) zeroBox rootBox = some (mid (⟨39, by decide⟩ : Fin 42)) := by decide +kernel
set_option maxHeartbeats 0 in
theorem dt39_eval :
    Ft.box (tWhole (⟨39, by decide⟩ : Fin 42)) zeroBox rootBox = some (dt (⟨39, by decide⟩ : Fin 42)) := by decide +kernel

set_option maxHeartbeats 0 in
theorem mid40_eval :
    F.box (tMiddle (⟨40, by decide⟩ : Fin 42)) zeroBox rootBox = some (mid (⟨40, by decide⟩ : Fin 42)) := by decide +kernel
set_option maxHeartbeats 0 in
theorem dt40_eval :
    Ft.box (tWhole (⟨40, by decide⟩ : Fin 42)) zeroBox rootBox = some (dt (⟨40, by decide⟩ : Fin 42)) := by decide +kernel

set_option maxHeartbeats 0 in
theorem mid41_eval :
    F.box (tMiddle (⟨41, by decide⟩ : Fin 42)) zeroBox rootBox = some (mid (⟨41, by decide⟩ : Fin 42)) := by decide +kernel
set_option maxHeartbeats 0 in
theorem dt41_eval :
    Ft.box (tWhole (⟨41, by decide⟩ : Fin 42)) zeroBox rootBox = some (dt (⟨41, by decide⟩ : Fin 42)) := by decide +kernel

end PlatypusV2.M4EarlyBoundaryLiterals

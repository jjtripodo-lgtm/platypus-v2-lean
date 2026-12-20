module

public import PlatypusV2.M4EarlyBoundaryLiteralData

@[expose] public section

namespace PlatypusV2.M4EarlyBoundaryLiterals
open M4RationalInterpreter M4ActualGrid

set_option maxHeartbeats 0 in
theorem mid18_eval :
    F.box (tMiddle (⟨18, by decide⟩ : Fin 42)) zeroBox rootBox = some (mid (⟨18, by decide⟩ : Fin 42)) := by decide +kernel
set_option maxHeartbeats 0 in
theorem dt18_eval :
    Ft.box (tWhole (⟨18, by decide⟩ : Fin 42)) zeroBox rootBox = some (dt (⟨18, by decide⟩ : Fin 42)) := by decide +kernel

set_option maxHeartbeats 0 in
theorem mid19_eval :
    F.box (tMiddle (⟨19, by decide⟩ : Fin 42)) zeroBox rootBox = some (mid (⟨19, by decide⟩ : Fin 42)) := by decide +kernel
set_option maxHeartbeats 0 in
theorem dt19_eval :
    Ft.box (tWhole (⟨19, by decide⟩ : Fin 42)) zeroBox rootBox = some (dt (⟨19, by decide⟩ : Fin 42)) := by decide +kernel

set_option maxHeartbeats 0 in
theorem mid20_eval :
    F.box (tMiddle (⟨20, by decide⟩ : Fin 42)) zeroBox rootBox = some (mid (⟨20, by decide⟩ : Fin 42)) := by decide +kernel
set_option maxHeartbeats 0 in
theorem dt20_eval :
    Ft.box (tWhole (⟨20, by decide⟩ : Fin 42)) zeroBox rootBox = some (dt (⟨20, by decide⟩ : Fin 42)) := by decide +kernel

set_option maxHeartbeats 0 in
theorem mid21_eval :
    F.box (tMiddle (⟨21, by decide⟩ : Fin 42)) zeroBox rootBox = some (mid (⟨21, by decide⟩ : Fin 42)) := by decide +kernel
set_option maxHeartbeats 0 in
theorem dt21_eval :
    Ft.box (tWhole (⟨21, by decide⟩ : Fin 42)) zeroBox rootBox = some (dt (⟨21, by decide⟩ : Fin 42)) := by decide +kernel

set_option maxHeartbeats 0 in
theorem mid22_eval :
    F.box (tMiddle (⟨22, by decide⟩ : Fin 42)) zeroBox rootBox = some (mid (⟨22, by decide⟩ : Fin 42)) := by decide +kernel
set_option maxHeartbeats 0 in
theorem dt22_eval :
    Ft.box (tWhole (⟨22, by decide⟩ : Fin 42)) zeroBox rootBox = some (dt (⟨22, by decide⟩ : Fin 42)) := by decide +kernel

set_option maxHeartbeats 0 in
theorem mid23_eval :
    F.box (tMiddle (⟨23, by decide⟩ : Fin 42)) zeroBox rootBox = some (mid (⟨23, by decide⟩ : Fin 42)) := by decide +kernel
set_option maxHeartbeats 0 in
theorem dt23_eval :
    Ft.box (tWhole (⟨23, by decide⟩ : Fin 42)) zeroBox rootBox = some (dt (⟨23, by decide⟩ : Fin 42)) := by decide +kernel

end PlatypusV2.M4EarlyBoundaryLiterals

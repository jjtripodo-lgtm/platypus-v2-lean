module

public import PlatypusV2.M4EarlyBoundaryLiteralData

@[expose] public section

namespace PlatypusV2.M4EarlyBoundaryLiterals
open M4RationalInterpreter M4ActualGrid

set_option maxHeartbeats 0 in
theorem mid6_eval :
    F.box (tMiddle (⟨6, by decide⟩ : Fin 42)) zeroBox rootBox = some (mid (⟨6, by decide⟩ : Fin 42)) := by decide +kernel
set_option maxHeartbeats 0 in
theorem dt6_eval :
    Ft.box (tWhole (⟨6, by decide⟩ : Fin 42)) zeroBox rootBox = some (dt (⟨6, by decide⟩ : Fin 42)) := by decide +kernel

set_option maxHeartbeats 0 in
theorem mid7_eval :
    F.box (tMiddle (⟨7, by decide⟩ : Fin 42)) zeroBox rootBox = some (mid (⟨7, by decide⟩ : Fin 42)) := by decide +kernel
set_option maxHeartbeats 0 in
theorem dt7_eval :
    Ft.box (tWhole (⟨7, by decide⟩ : Fin 42)) zeroBox rootBox = some (dt (⟨7, by decide⟩ : Fin 42)) := by decide +kernel

set_option maxHeartbeats 0 in
theorem mid8_eval :
    F.box (tMiddle (⟨8, by decide⟩ : Fin 42)) zeroBox rootBox = some (mid (⟨8, by decide⟩ : Fin 42)) := by decide +kernel
set_option maxHeartbeats 0 in
theorem dt8_eval :
    Ft.box (tWhole (⟨8, by decide⟩ : Fin 42)) zeroBox rootBox = some (dt (⟨8, by decide⟩ : Fin 42)) := by decide +kernel

set_option maxHeartbeats 0 in
theorem mid9_eval :
    F.box (tMiddle (⟨9, by decide⟩ : Fin 42)) zeroBox rootBox = some (mid (⟨9, by decide⟩ : Fin 42)) := by decide +kernel
set_option maxHeartbeats 0 in
theorem dt9_eval :
    Ft.box (tWhole (⟨9, by decide⟩ : Fin 42)) zeroBox rootBox = some (dt (⟨9, by decide⟩ : Fin 42)) := by decide +kernel

set_option maxHeartbeats 0 in
theorem mid10_eval :
    F.box (tMiddle (⟨10, by decide⟩ : Fin 42)) zeroBox rootBox = some (mid (⟨10, by decide⟩ : Fin 42)) := by decide +kernel
set_option maxHeartbeats 0 in
theorem dt10_eval :
    Ft.box (tWhole (⟨10, by decide⟩ : Fin 42)) zeroBox rootBox = some (dt (⟨10, by decide⟩ : Fin 42)) := by decide +kernel

set_option maxHeartbeats 0 in
theorem mid11_eval :
    F.box (tMiddle (⟨11, by decide⟩ : Fin 42)) zeroBox rootBox = some (mid (⟨11, by decide⟩ : Fin 42)) := by decide +kernel
set_option maxHeartbeats 0 in
theorem dt11_eval :
    Ft.box (tWhole (⟨11, by decide⟩ : Fin 42)) zeroBox rootBox = some (dt (⟨11, by decide⟩ : Fin 42)) := by decide +kernel

end PlatypusV2.M4EarlyBoundaryLiterals

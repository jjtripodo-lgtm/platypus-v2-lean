module

public import PlatypusV2.M4EarlyBoundaryLiteralData

@[expose] public section

namespace PlatypusV2.M4EarlyBoundaryLiterals
open M4RationalInterpreter M4ActualGrid

set_option maxHeartbeats 0 in
theorem mid12_eval :
    F.box (tMiddle (⟨12, by decide⟩ : Fin 42)) zeroBox rootBox = some (mid (⟨12, by decide⟩ : Fin 42)) := by decide +kernel
set_option maxHeartbeats 0 in
theorem dt12_eval :
    Ft.box (tWhole (⟨12, by decide⟩ : Fin 42)) zeroBox rootBox = some (dt (⟨12, by decide⟩ : Fin 42)) := by decide +kernel

set_option maxHeartbeats 0 in
theorem mid13_eval :
    F.box (tMiddle (⟨13, by decide⟩ : Fin 42)) zeroBox rootBox = some (mid (⟨13, by decide⟩ : Fin 42)) := by decide +kernel
set_option maxHeartbeats 0 in
theorem dt13_eval :
    Ft.box (tWhole (⟨13, by decide⟩ : Fin 42)) zeroBox rootBox = some (dt (⟨13, by decide⟩ : Fin 42)) := by decide +kernel

set_option maxHeartbeats 0 in
theorem mid14_eval :
    F.box (tMiddle (⟨14, by decide⟩ : Fin 42)) zeroBox rootBox = some (mid (⟨14, by decide⟩ : Fin 42)) := by decide +kernel
set_option maxHeartbeats 0 in
theorem dt14_eval :
    Ft.box (tWhole (⟨14, by decide⟩ : Fin 42)) zeroBox rootBox = some (dt (⟨14, by decide⟩ : Fin 42)) := by decide +kernel

set_option maxHeartbeats 0 in
theorem mid15_eval :
    F.box (tMiddle (⟨15, by decide⟩ : Fin 42)) zeroBox rootBox = some (mid (⟨15, by decide⟩ : Fin 42)) := by decide +kernel
set_option maxHeartbeats 0 in
theorem dt15_eval :
    Ft.box (tWhole (⟨15, by decide⟩ : Fin 42)) zeroBox rootBox = some (dt (⟨15, by decide⟩ : Fin 42)) := by decide +kernel

set_option maxHeartbeats 0 in
theorem mid16_eval :
    F.box (tMiddle (⟨16, by decide⟩ : Fin 42)) zeroBox rootBox = some (mid (⟨16, by decide⟩ : Fin 42)) := by decide +kernel
set_option maxHeartbeats 0 in
theorem dt16_eval :
    Ft.box (tWhole (⟨16, by decide⟩ : Fin 42)) zeroBox rootBox = some (dt (⟨16, by decide⟩ : Fin 42)) := by decide +kernel

set_option maxHeartbeats 0 in
theorem mid17_eval :
    F.box (tMiddle (⟨17, by decide⟩ : Fin 42)) zeroBox rootBox = some (mid (⟨17, by decide⟩ : Fin 42)) := by decide +kernel
set_option maxHeartbeats 0 in
theorem dt17_eval :
    Ft.box (tWhole (⟨17, by decide⟩ : Fin 42)) zeroBox rootBox = some (dt (⟨17, by decide⟩ : Fin 42)) := by decide +kernel

end PlatypusV2.M4EarlyBoundaryLiterals

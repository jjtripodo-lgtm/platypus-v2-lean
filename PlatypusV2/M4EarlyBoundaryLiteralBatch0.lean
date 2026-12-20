module

public import PlatypusV2.M4EarlyBoundaryLiteralData

@[expose] public section

namespace PlatypusV2.M4EarlyBoundaryLiterals
open M4RationalInterpreter M4ActualGrid

set_option maxHeartbeats 0 in
theorem mid0_eval :
    F.box (tMiddle (⟨0, by decide⟩ : Fin 42)) zeroBox rootBox = some (mid (⟨0, by decide⟩ : Fin 42)) := by decide +kernel
set_option maxHeartbeats 0 in
theorem dt0_eval :
    Ft.box (tWhole (⟨0, by decide⟩ : Fin 42)) zeroBox rootBox = some (dt (⟨0, by decide⟩ : Fin 42)) := by decide +kernel

set_option maxHeartbeats 0 in
theorem mid1_eval :
    F.box (tMiddle (⟨1, by decide⟩ : Fin 42)) zeroBox rootBox = some (mid (⟨1, by decide⟩ : Fin 42)) := by decide +kernel
set_option maxHeartbeats 0 in
theorem dt1_eval :
    Ft.box (tWhole (⟨1, by decide⟩ : Fin 42)) zeroBox rootBox = some (dt (⟨1, by decide⟩ : Fin 42)) := by decide +kernel

set_option maxHeartbeats 0 in
theorem mid2_eval :
    F.box (tMiddle (⟨2, by decide⟩ : Fin 42)) zeroBox rootBox = some (mid (⟨2, by decide⟩ : Fin 42)) := by decide +kernel
set_option maxHeartbeats 0 in
theorem dt2_eval :
    Ft.box (tWhole (⟨2, by decide⟩ : Fin 42)) zeroBox rootBox = some (dt (⟨2, by decide⟩ : Fin 42)) := by decide +kernel

set_option maxHeartbeats 0 in
theorem mid3_eval :
    F.box (tMiddle (⟨3, by decide⟩ : Fin 42)) zeroBox rootBox = some (mid (⟨3, by decide⟩ : Fin 42)) := by decide +kernel
set_option maxHeartbeats 0 in
theorem dt3_eval :
    Ft.box (tWhole (⟨3, by decide⟩ : Fin 42)) zeroBox rootBox = some (dt (⟨3, by decide⟩ : Fin 42)) := by decide +kernel

set_option maxHeartbeats 0 in
theorem mid4_eval :
    F.box (tMiddle (⟨4, by decide⟩ : Fin 42)) zeroBox rootBox = some (mid (⟨4, by decide⟩ : Fin 42)) := by decide +kernel
set_option maxHeartbeats 0 in
theorem dt4_eval :
    Ft.box (tWhole (⟨4, by decide⟩ : Fin 42)) zeroBox rootBox = some (dt (⟨4, by decide⟩ : Fin 42)) := by decide +kernel

set_option maxHeartbeats 0 in
theorem mid5_eval :
    F.box (tMiddle (⟨5, by decide⟩ : Fin 42)) zeroBox rootBox = some (mid (⟨5, by decide⟩ : Fin 42)) := by decide +kernel
set_option maxHeartbeats 0 in
theorem dt5_eval :
    Ft.box (tWhole (⟨5, by decide⟩ : Fin 42)) zeroBox rootBox = some (dt (⟨5, by decide⟩ : Fin 42)) := by decide +kernel

end PlatypusV2.M4EarlyBoundaryLiterals

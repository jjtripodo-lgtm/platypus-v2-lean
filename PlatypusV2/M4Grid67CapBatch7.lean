module

public import PlatypusV2.M4Grid67CapLiterals
public import PlatypusV2.M4NativePayoffGrid67

@[expose] public section

namespace PlatypusV2.M4Grid67ExactBudget

set_option maxHeartbeats 0 in
theorem cap63_eq : M4NativePayoffGrid67.capQ (⟨63, by decide⟩ : Fin 67) = literal (⟨63, by decide⟩ : Fin 67) := by decide +kernel

set_option maxHeartbeats 0 in
theorem cap64_eq : M4NativePayoffGrid67.capQ (⟨64, by decide⟩ : Fin 67) = literal (⟨64, by decide⟩ : Fin 67) := by decide +kernel

set_option maxHeartbeats 0 in
theorem cap65_eq : M4NativePayoffGrid67.capQ (⟨65, by decide⟩ : Fin 67) = literal (⟨65, by decide⟩ : Fin 67) := by decide +kernel

set_option maxHeartbeats 0 in
theorem cap66_eq : M4NativePayoffGrid67.capQ (⟨66, by decide⟩ : Fin 67) = literal (⟨66, by decide⟩ : Fin 67) := by decide +kernel

end PlatypusV2.M4Grid67ExactBudget

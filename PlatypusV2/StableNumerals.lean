module
public import Mathlib.Data.Nat.Init

@[expose] public section

namespace PlatypusV2.StableNumerals
theorem two : Nat.AtLeastTwo 2 := ⟨by decide⟩
theorem three : Nat.AtLeastTwo 3 := ⟨by decide⟩
theorem six : Nat.AtLeastTwo 6 := ⟨by decide⟩
theorem nine : Nat.AtLeastTwo 9 := ⟨by decide⟩
end PlatypusV2.StableNumerals

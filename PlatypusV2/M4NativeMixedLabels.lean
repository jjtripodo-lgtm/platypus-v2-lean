module
public import PlatypusV2.M4NativeMixedPinch

@[expose] public section

namespace PlatypusV2.M4NativeMixedPinch
open Finset Matrix PlanePhysicalFlags PlanePhysicalPinch PlaneSectorDensity PlaneEntropyChain
open scoped ComplexOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def labels : (Option ι → Bool) ≃ Finset (Option ι) where
  toFun z := univ.filter (fun i => z i = true)
  invFun S i := decide (i ∈ S)
  left_inv z := by
    funext i
    cases hi : z i <;> simp [hi]
  right_inv S := by ext i; simp

noncomputable def mass (ρ : Matrix (InMixed ι) (InMixed ι) ℂ) (S : Finset (Option ι)) :=
  sectorMass (labels.symm S) ρ

theorem mass_sum {ρ : Matrix (InMixed ι) (InMixed ι) ℂ}
    (hρ : ρ.PosSemidef) (hρ1 : ρ.trace=1) : ∑ S, mass ρ S = 1 := by
  exact (Equiv.sum_comp labels.symm (fun z => sectorMass z ρ)).trans (sectorMass_sum hρ hρ1)

theorem label_entropy_eq (p : ι → ℝ) (ρ : Matrix (InMixed ι) (InMixed ι) ℂ) :
    shannon (fun z => sectorMass z ρ) +
        (∑ z : Option ι → Bool, sectorMass z ρ *
          ∑ i : PlaneFlagIndex.OutsideSite z, nativeResetLog p i.1) =
    ∑ S : Finset (Option ι), mass ρ S *
          ((∑ i ∈ Finset.univ \ S, nativeResetLog p i)-Real.log (mass ρ S)) := by
  rw [← (Equiv.sum_comp labels (fun S : Finset (Option ι) => mass ρ S *
          ((∑ i ∈ Finset.univ \ S, nativeResetLog p i)-Real.log (mass ρ S))))]
  unfold shannon
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro z _
  rw [show mass ρ (labels z) = sectorMass z ρ by simp [mass]]
  have he : (∑ i : PlaneFlagIndex.OutsideSite z, nativeResetLog p i.1) =
      ∑ i ∈ Finset.univ \ labels z, nativeResetLog p i := by
    symm
    apply Finset.sum_subtype
    intro i
    cases hi : z i <;> simp [labels,hi]
  rw [he,Real.negMulLog_eq_neg]
  ring

#print axioms mass_sum
#print axioms label_entropy_eq
end PlatypusV2.M4NativeMixedPinch

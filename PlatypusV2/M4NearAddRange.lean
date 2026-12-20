module
public import PlatypusV2.M4NativeMixedAttainment

@[expose] public section

namespace PlatypusV2.M4NativeMixedPinch
open Matrix Finset PlanePhysicalPinch HeterogeneousPlatypus M4SlackClock
open scoped ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

abbrev MixedDensity (ι : Type*) [Fintype ι] [DecidableEq ι] :=
  {ρ : Matrix (InMixed ι) (InMixed ι) ℂ // ρ.PosSemidef ∧ ρ.trace=1}

/-- One-shot native mixed coherent information in nats. This supremum does
not posit or encode a coding theorem or a many-M4 additivity assertion. -/
noncomputable def mixedValue (p : ι → ℝ) :=
  sSup (Set.range fun ρ : MixedDensity ι => coherent (reset p) ρ.1 ρ.2.1)

theorem physical_m4_mixed_nearadd_range
    {κ : Type*} [Fintype κ]
    {s : ℝ} (hs : 1 < s) (he : s^3=s^2+1)
    (u v cap : κ → ℝ) (hu : ∀ i, 0 ≤ u i)
    (huv : ∀ i, u i ≤ v i) (hv : ∀ i, v i ≤ 1) (hc : ∀ i, 0 ≤ cap i)
    (hcap : ∀ t ∈ Set.Ioo (0:ℝ) 1, ∀ z ≥ 0,
      M4ActualGrid.F.real t z (Real.log s) ≤ stepRate u v cap t)
    (p : ι → ℝ) (hp : ∀ i, p i ∈ Set.Icc (1/2:ℝ) 1) :
    Real.log s + (∑ i, Real.log (scalarCapacityValue (p i))) ≤ mixedValue p ∧
    mixedValue p ≤ Real.log s + (∑ i, Real.log (scalarCapacityValue (p i))) +
      ∑ i, cap i*(v i-u i) := by
  have hup (ρ : MixedDensity ι) :
      coherent (reset p) ρ.1 ρ.2.1 ≤ Real.log s + (∑ i, Real.log (scalarCapacityValue (p i))) +
        ∑ i, cap i*(v i-u i) := by
    have h := physical_mixed_nearadd_closed hs he u v cap hu huv hv hc hcap p hp ρ.1 ρ.2.1 ρ.2.2
    linarith only [h]
  obtain ⟨ρ,hρ,htr,hl⟩ := native_mixed_product_attainment hs he p hp
  have hmem : Real.log s + (∑ i, Real.log (scalarCapacityValue (p i))) ∈
      Set.range (fun ρ : MixedDensity ι => coherent (reset p) ρ.1 ρ.2.1) :=
    ⟨⟨ρ,hρ,htr⟩,hl⟩
  have hbdd : BddAbove (Set.range (fun ρ : MixedDensity ι => coherent (reset p) ρ.1 ρ.2.1)) :=
    ⟨_,by rintro _ ⟨r,rfl⟩; exact hup r⟩
  exact ⟨le_csSup hbdd hmem, csSup_le ⟨_,hmem⟩ (by rintro _ ⟨r,rfl⟩; exact hup r)⟩

#print axioms physical_m4_mixed_nearadd_range
end PlatypusV2.M4NativeMixedPinch

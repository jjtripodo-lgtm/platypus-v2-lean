module
public import PlatypusV2.StableNumerals

public import PlatypusV2.M4LiteralIntegralManuscriptCrosswalk
public import PlatypusV2.M4ScalarMaximum
public import PlatypusV2.M4NativeMixedAttainment

@[expose] public section

local notation "r2ₛ" => (@OfNat.ofNat ℝ 2 (@instOfNatAtLeastTwo ℝ 2 Real.instNatCast PlatypusV2.StableNumerals.two))

/-! Proof development for the named mathematical module.



 -/
namespace PlatypusV2.M4LiteralIntegralHeadline
open Set Finset Matrix PlanePhysicalFlags PlanePhysicalPinch PlaneReceiverEntropy
open PlaneProductAttainment PlaneEntropyChain HeterogeneousPlatypus
open M4LiteralIntegralManuscriptCrosswalk M4NativeMixedPinch
open scoped Interval ComplexOrder

noncomputable def R0 : ℝ :=
  @Classical.choose ℝ (fun s => 1 < s ∧ s < r2ₛ ∧ s^3 = s^2 + 1)
    M4ScalarMaximum.exists_plastic_root

theorem R0_spec : 1 < R0 ∧ R0^3 = R0^2+1 := by
  have h := Classical.choose_spec M4ScalarMaximum.exists_plastic_root
  exact ⟨h.1,h.2.2⟩

noncomputable def E : ℝ := ∫ t in 0..1, texEnvelope (Real.log R0) t

noncomputable def baseline {I : Type*} [Fintype I] (p : I → ℝ) : ℝ :=
  Real.log R0 + ∑ i, Real.log (HeterogeneousPlatypus.scalarCapacityValue (p i))

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- This is the same native product used by native_mixed_product_attainment.
The conclusion now exposes every site's idle probability and the actual
product state, rather than hiding it behind an arbitrary input witness. -/
theorem literal_baseline_product_witness
    (p : I → ℝ) (hp : ∀ i, p i ∈ Set.Icc (1/2:ℝ) 1) :
    ∃ q : Option I → ℝ, ∃ hq : ∀ i, q i ∈ Set.Icc 0 1,
      (alignedProduct q leading).trace = 1 ∧
      coherent (reset p) (alignedProduct q leading) (alignedProduct_psd q leading hq) =
        baseline p := by
  obtain ⟨hs,hes⟩ := R0_spec
  obtain ⟨mQ,hmQ,hMQ,_,hattQ⟩ := M4ScalarMaximum.pure_coherent_attainment hs hes
  choose mB hmB hattB using fun i => scalar_site_attainment_closed (hp i)
  let m (i : Option I) := i.elim mQ mB
  have hdom (i) : idleFrom m i ∈ Set.Icc (0:ℝ) 1 := by
    cases i with
    | none => exact ⟨by change 0 ≤ 1-mQ; linarith,by change 1-mQ ≤ 1; linarith⟩
    | some j => exact ⟨by change 0 ≤ 1-mB j; linarith [(hmB j).2],
        by change 1-mB j ≤ 1; linarith [(hmB j).1]⟩
  have hp' (i) : p i ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith [(hp i).1],(hp i).2⟩
  refine ⟨idleFrom m,hdom,alignedProduct_trace _ _,?_⟩
  unfold baseline
  rw [product_coherent_score _ _ _ hdom (reset_normalized p hp'),Fintype.sum_option,
    native_q_site_score p hp' m hMQ,show m none = mQ by rfl,hattQ]
  congr 1
  apply sum_congr rfl
  intro j _
  rw [native_b_site_score p hp' m j]
  exact hattB j

end PlatypusV2.M4LiteralIntegralHeadline

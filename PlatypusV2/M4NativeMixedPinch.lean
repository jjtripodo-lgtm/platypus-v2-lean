module
public import PlatypusV2.PlaneReceiverEntropy
public import PlatypusV2.PlanePhysicalFlagTrace
public import PlatypusV2.M4MixedFlowData

@[expose] public section

namespace PlatypusV2.M4NativeMixedPinch
open Matrix Finset PlanePhysicalFlags PlanePhysicalPinch PlaneReceiverEntropy PlaneSectorDensity
open PlanePhysicalFlagTrace PlaneEntropyChain
open scoped ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def nativeResetLog (p : ι → ℝ) (i : Option ι) : ℝ :=
  i.elim (Real.log 3) (fun j => Real.binEntropy (p j))

abbrev Site : Option ι → Type
  | none => Fin 3
  | some _ => Bool

instance (i : Option ι) : Fintype (Site i) := by
  cases i
  · exact inferInstanceAs (Fintype (Fin 3))
  · exact inferInstanceAs (Fintype Bool)
instance (i : Option ι) : DecidableEq (Site i) := by
  cases i
  · exact inferInstanceAs (DecidableEq (Fin 3))
  · exact inferInstanceAs (DecidableEq Bool)

noncomputable def siteProb (p : ι → ℝ) : ∀ i : Option ι, Site i → ℝ
  | none, _ => 1/3
  | some j, b => if b then 1-p j else p j

noncomputable def reset (p : ι → ℝ) : ∀ i : Option ι, Env (Site i) Empty → ℂ
  | i, .inl a => Real.sqrt (siteProb p i a)
  | _, .inr z => Empty.elim z

abbrev InMixed (ι : Type*) := Inputs (Site (ι := ι))

omit [Fintype ι] [DecidableEq ι] in
theorem resetProb_eq (p : ι → ℝ) (hp : ∀ j, p j ∈ Set.Icc (0:ℝ) 1)
    (i : Option ι) (a : Site i) :
    resetProb (reset p) i (Sum.inl a) = siteProb p i a := by
  have h : 0 ≤ siteProb p i a := by
    cases i with
    | none => norm_num [siteProb]
    | some j =>
      cases a
      · exact (hp j).1
      · exact sub_nonneg.mpr (hp j).2
  rw [resetProb,reset,Complex.normSq_ofReal,Real.mul_self_sqrt h]

omit [Fintype ι] [DecidableEq ι] in
theorem reset_normalized (p : ι → ℝ) (hp : ∀ j, p j ∈ Set.Icc (0:ℝ) 1) (i : Option ι) :
    ∑ e : Env (Site i) Empty, resetProb (reset p) i e = 1 := by
  rw [Fintype.sum_sum_type]
  simp only [Fintype.sum_empty,add_zero,resetProb_eq p hp]
  cases i with
  | none => change (∑ _ : Fin 3, (1/3:ℝ)) = 1; norm_num
  | some j => change (∑ b : Bool, if b then 1-p j else p j) = 1; simp

omit [Fintype ι] [DecidableEq ι] in
theorem reset_entropy (p : ι → ℝ) (hp : ∀ j, p j ∈ Set.Icc (0:ℝ) 1) (i : Option ι) :
    shannon (resetProb (reset p) i) = nativeResetLog p i := by
  unfold shannon
  rw [Fintype.sum_sum_type]
  simp only [Fintype.sum_empty,add_zero,resetProb_eq p hp]
  cases i with
  | none =>
    change (∑ _ : Fin 3, Real.negMulLog (1/3)) = Real.log 3
    simp [Real.negMulLog]
  | some j =>
    change (∑ b : Bool, Real.negMulLog (if b then 1-p j else p j)) = Real.binEntropy (p j)
    simp [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog_def]

theorem physical_mixed_pinched_objective
    (p : ι → ℝ) (hp : ∀ j, p j ∈ Set.Icc (0:ℝ) 1)
    (ρ : Matrix (InMixed ι) (InMixed ι) ℂ) (hρ : ρ.PosSemidef) (hρ1 : ρ.trace=1) :
    (∑ z : Option ι → Bool, sectorMass z ρ) = 1 ∧
    Matrix.trace (tensorEnv (P := Site) (Q := fun _ => Empty) (reset p) ρ) = 1 ∧
    coherent (reset p) ρ hρ ≤
      shannon (fun z => sectorMass z ρ) +
        (∑ z : Option ι → Bool, sectorMass z ρ *
          ∑ i : PlaneFlagIndex.OutsideSite z, nativeResetLog p i.1) -
        TriangleMatrixEntropy.entropy _ (tensorEnv_psd (reset p) hρ) := by
  refine ⟨sectorMass_sum hρ hρ1,?_,?_⟩
  · have hin (i : Option ι) :
      (∑ a : Site i, reset p i (Sum.inl a) * (starRingEnd ℂ) (reset p i (Sum.inl a))) = ((fun _ : Option ι => (1:ℝ)) i : ℂ) := by
      simp_rw [Complex.mul_conj]
      rw [← Complex.ofReal_sum]
      have hn := reset_normalized p hp i
      rw [Fintype.sum_sum_type] at hn
      simpa [resetProb] using congrArg Complex.ofReal hn
    have hout (i : Option ι) :
      (∑ a : Empty, reset p i (Sum.inr a) * (starRingEnd ℂ) (reset p i (Sum.inr a))) =
        ((1-(fun _ : Option ι => (1:ℝ)) i : ℝ) : ℂ) := by simp
    unfold Matrix.trace Matrix.diag
    rw [tensorEnv_trace_preserved (reset p) (fun _ => 1) hin hout ρ,hρ1]
  · have hh := generalized_plane_pinch_monotone (reset p) ρ hρ
    apply hh.trans
    unfold coherent
    rw [receiver_entropy_formula _ (reset_normalized p hp) _ hρ]
    simp_rw [reset_entropy p hp]
    have henv : tensorEnv (reset p) (activityPinch ρ) = tensorEnv (reset p) ρ :=
      funext (fun i => funext (fun j => tensorEnv_activity_pinch (reset p) ρ i j))
    have aux (A B : Matrix (Envs (Site (ι := ι)) (fun _ => Empty)) _ ℂ)
        (hA : A.PosSemidef) (hB : B.PosSemidef) (h : A=B) :
        TriangleMatrixEntropy.entropy A hA = TriangleMatrixEntropy.entropy B hB := by
      subst B
      rfl
    rw [aux _ _ (tensorEnv_psd (reset p) (activityPinch_psd hρ)) (tensorEnv_psd (reset p) hρ) henv]

#print axioms physical_mixed_pinched_objective
end PlatypusV2.M4NativeMixedPinch

module
public import PlatypusV2.M4LiteralScheduleMeasure
public import PlatypusV2.M4NearAddRange
public import PlatypusV2.M4StepPrimitive

/-! Proof development for the named mathematical module.
 -/
public section
namespace PlatypusV2.M4LiteralIntegralSchedule
open Set Finset MeasureTheory M4SlackClock
open scoped Interval
variable (e : ℝ → ℝ)

/-- Conclude the literal upper bound by the horizon integral from the compact
supremum and open zero-tail facts, not from a fixed certified grid. -/
theorem physical_mixed_literal_upper_of_prefix
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {s : ℝ} (hs : 1 < s) (hsEq : s^3 = s^2+1)
    (T : ℚ) (hT0 : 0 < (T:ℝ)) (hT1 : (T:ℝ) < 1)
    (he : ContinuousOn e (Icc 0 (T:ℝ)))
    (hen : ∀ t ∈ Icc 0 (T:ℝ), 0 ≤ e t)
    (htail : ∀ t ∈ Ioo (T:ℝ) 1, e t = 0)
    (hpay : ∀ t ∈ Ioo (0:ℝ) 1, ∀ z ≥ 0, M4ActualGrid.F.real t z (Real.log s) ≤ e t)
    (p : ι → ℝ) (hp : ∀ i, p i ∈ Icc (1/2:ℝ) 1) :
    M4NativeMixedPinch.mixedValue p ≤ Real.log s +
      (∑ i, Real.log (HeterogeneousPlatypus.scalarCapacityValue (p i))) +
      ∫ t in 0..1, e t := by
  let baseline := Real.log s + ∑ i, Real.log (HeterogeneousPlatypus.scalarCapacityValue (p i))
  let E := ∫ t in 0..1, e t
  by_contra! hbad
  let δ := (M4NativeMixedPinch.mixedValue p - (baseline+E))/2
  have hδ : 0 < δ := by change 0 < (_ - (baseline+E))/2; linarith only [hbad]
  obtain ⟨N,hN,c,hc,hbound,hbudget⟩ :=
    exists_rational_prefix_cap_with_cost e T hT0 hT1.le he hen htail hδ
  let u : Fin N → ℝ := fun j => knot T N j
  let v : Fin N → ℝ := fun j => knot T N (j.val+1)
  let cap : Fin N → ℝ := fun j => c j
  have hm := knot_mono hT0.le N
  have hl := knot_last (T:ℝ) (Nat.ne_of_gt hN)
  have hu (j : Fin N) : 0 ≤ u j := by simpa [u,knot] using hm (Nat.zero_le j.val)
  have huv (j : Fin N) : u j ≤ v j := hm (Nat.le_succ j.val)
  have hv (j : Fin N) : v j ≤ 1 := by
    have hnode : v j ≤ knot T N N := hm (Nat.succ_le_of_lt j.isLt)
    rw [hl] at hnode
    exact hnode.trans hT1.le
  have hdom (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) (z : ℝ) (hz : 0 ≤ z) :
      M4ActualGrid.F.real t z (Real.log s) ≤ stepRate u v cap t := by
    apply (hpay t ht z hz).trans
    by_cases htT : t ≤ (T:ℝ)
    · obtain ⟨j,hjL,hjR⟩ := knot_cover hT0 hN ht.1 htT
      have hsingle : cap j ≤ stepRate u v cap t := by
        have hh := Finset.single_le_sum (s := Finset.univ)
          (f := fun i => cap i*((if u i<t then 1 else 0)-(if v i<t then 1 else 0)))
          (fun i _ => by
            apply mul_nonneg (hc i)
            by_cases hi : v i < t
            · simp [hi,(huv i).trans_lt hi]
            · simp [hi]
              split <;> norm_num) (Finset.mem_univ j)
        simpa [stepRate,show u j<t from hjL,not_lt.mpr (show t≤v j from hjR)] using hh
      exact (hbound j t ⟨hjL.le,hjR⟩).trans hsingle
    · rw [htail t ⟨lt_of_not_ge htT,ht.2⟩]
      exact stepRate_nonnegative u v cap huv hc t
  have hbase := (M4NativeMixedPinch.physical_m4_mixed_nearadd_range hs hsEq
    u v cap hu huv hv hc (fun t ht z hz => hdom t ht z hz) p hp).2
  change M4NativeMixedPinch.mixedValue p ≤ baseline + (∑ j, cap j*(v j-u j)) at hbase
  have hacc : (∑ j, cap j*(v j-u j)) ≤ E+δ := hbudget
  change baseline+E < M4NativeMixedPinch.mixedValue p at hbad
  dsimp [δ] at hacc
  linarith only [hbase,hacc,hbad]

#print axioms physical_mixed_literal_upper_of_prefix
end PlatypusV2.M4LiteralIntegralSchedule

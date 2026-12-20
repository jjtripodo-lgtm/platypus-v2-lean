module

public import PlatypusV2.M4LiteralScheduleMeasure
public import PlatypusV2.M4TexIntegralGridStrict
import PlatypusV2.M4ActualEnvelopeNativeOrder

@[expose] public section

/-! Proof development for the named mathematical module. -/
namespace PlatypusV2.M4PrintedRationalSchedule
open Set Finset MeasureTheory
open scoped Interval
open M4ActualGrid M4LiteralIntegralActualEnvelope
open M4LiteralIntegralManuscriptCrosswalk M4LiteralIntegralSchedule
open M4ActualEnvelopeNativeOrder

/-- Closed prefix cells bound the native payoff, including the time seams.
The tail is already exactly zero in the envelope. Only the open physical
time horizon is used, so the singular printed clock at t=1 is not evaluated. -/
theorem printed_prefix_cap_with_cost (R : ℝ) (hR : 1 < R) (hpoly : R^3 = R^2+1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, 0 < N ∧ ∃ cap : Fin N → ℚ,
      (∀ j, 0 ≤ (cap j:ℝ)) ∧
      (∀ j : Fin N, ∀ t ∈ Icc (knot (67/256:ℝ) N j)
          (knot (67/256:ℝ) N (j.val+1)), ∀ z ≥ 0,
        F.real t z (Real.log R) ≤ (cap j:ℝ)) ∧
      (∑ j : Fin N, (cap j:ℝ)*(knot (67/256:ℝ) N (j.val+1)-knot (67/256:ℝ) N j)) ≤
        (∫ t in 0..1, texEnvelope (Real.log R) t) + ε := by
  let T : ℚ := 67/256
  let a : ℝ := Real.log R
  have ha : 0 < a := Real.log_pos hR
  have hT0 : 0 < (T:ℝ) := by norm_num [T]
  have hT1 : (T:ℝ) < 1 := by norm_num [T]
  have hcast : (T:ℝ) = 67/256 := by norm_num [T]
  have hz (t : ℝ) (ht : t ∈ Ioo (T:ℝ) 1) : actualEnvelope a t = 0 :=
    envelope_zero_tail R hR hpoly t (by simpa only [hcast] using ht)
  obtain ⟨N,hN,cap,hcn,hrow,hcost⟩ := exists_rational_prefix_cap_with_cost
    (actualEnvelope a) T hT0 hT1.le (actualEnvelope_continuousOn ha hT1)
    (fun _ ht => actualEnvelope_nonneg ha (ht.2.trans_lt hT1)) hz hε
  have hnative (t : ℝ) (ht : t ∈ Ioo (T:ℝ) 1) (z : ℝ) (hzz : 0 ≤ z) :
      F.real t z a ≤ 0 :=
    M4NativePayoffGrid67.zero_tail R hR hpoly t z
      ⟨by simpa only [hcast] using ht.1.le,ht.2⟩ hzz
  have heq := tex_integral_eq_actual a ha (T:ℝ) hT0.le hT1 hnative
  rw [← heq] at hcost
  refine ⟨N,hN,cap,hcn,?_,by simpa only [hcast,a] using hcost⟩
  intro j t ht z hz0
  have hj : t ∈ Icc (knot (T:ℝ) N j) (knot (T:ℝ) N (j.val+1)) := by
    simpa only [hcast] using ht
  have hnode : knot (T:ℝ) N (j.val+1) ≤ knot (T:ℝ) N N :=
    knot_mono hT0.le N (Nat.succ_le_of_lt j.isLt)
  rw [knot_last (T:ℝ) (Nat.ne_of_gt hN)] at hnode
  have htime : t < 1 := (hj.2.trans hnode).trans_lt hT1
  refine (le_csSup (actual_values_bdd ha htime) ?_).trans (hrow j t hj)
  exact ⟨z,hz0,rfl⟩

/-- Strictness is inherited from the independently checked exact printed
integral bound by spending only half the positive gap on clock approximation. -/
theorem exists_printed_prefix_cap_lt_point002_bits (R : ℝ)
    (hR : 1 < R) (hpoly : R^3 = R^2+1) :
    ∃ N : ℕ, 0 < N ∧ ∃ cap : Fin N → ℚ,
      (∀ j, 0 ≤ (cap j:ℝ)) ∧
      (∀ j : Fin N, ∀ t ∈ Icc (knot (67/256:ℝ) N j)
          (knot (67/256:ℝ) N (j.val+1)), ∀ z ≥ 0,
        F.real t z (Real.log R) ≤ (cap j:ℝ)) ∧
      (∑ j : Fin N, (cap j:ℝ)*(knot (67/256:ℝ) N (j.val+1)-knot (67/256:ℝ) N j)) <
        Real.log 2/500 := by
  let E := ∫ t in 0..1, texEnvelope (Real.log R) t
  have hlt : E < Real.log 2/500 :=
    tex_integral_lt_point002_bits R hR hpoly
  let ε := (Real.log 2/500-E)/2
  have hε : 0 < ε := by dsimp [ε]; linarith
  obtain ⟨N,hN,cap,hcap,hrow,hc⟩ := printed_prefix_cap_with_cost R hR hpoly hε
  refine ⟨N,hN,cap,hcap,hrow,hc.trans_lt ?_⟩
  change E+ε < Real.log 2/500
  dsimp [ε]
  linarith

#print axioms printed_prefix_cap_with_cost
#print axioms exists_printed_prefix_cap_lt_point002_bits
end PlatypusV2.M4PrintedRationalSchedule

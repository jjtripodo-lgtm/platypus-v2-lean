module

public import PlatypusV2.M4LiteralIntegralProductCore
public import PlatypusV2.M4LiteralSchedulePhysicalAdapter
public import PlatypusV2.M4PrintedRationalSchedule
import PlatypusV2.M4ActualEnvelopeNativeOrder

@[expose] public section

/-! Proof development for the named mathematical module.

 -/
namespace PlatypusV2.M4LiteralIntegralHeadline
open Set Finset MeasureTheory
open scoped Interval ComplexOrder
open M4NativeMixedPinch PlanePhysicalFlags PlanePhysicalPinch PlaneProductAttainment
open M4LiteralIntegralManuscriptCrosswalk M4LiteralIntegralActualEnvelope
open M4ActualEnvelopeNativeOrder M4PrintedRationalSchedule M4LiteralIntegralSchedule
open M4SlackClock

variable {I : Type*} [Fintype I] [DecidableEq I]

private theorem strict_range (p : I → ℝ) (hp : ∀ i, p i ∈ Icc (1/2:ℝ) 1) :
    baseline p ≤ mixedValue p ∧ mixedValue p < baseline p + Real.log 2/500 := by
  obtain ⟨hs,hpoly⟩ := R0_spec
  obtain ⟨N,hN,C,hC,hrow,hcost⟩ :=
    exists_printed_prefix_cap_lt_point002_bits R0 hs hpoly
  let T : ℝ := 67/256
  let u (j : Fin N) := knot T N j
  let v (j : Fin N) := knot T N (j.val+1)
  let c (j : Fin N) : ℝ := C j
  have hT0 : 0 < T := by norm_num [T]
  have hT1 : T < 1 := by norm_num [T]
  have hm := knot_mono hT0.le N
  have hlast := knot_last T (Nat.ne_of_gt hN)
  have hu (j : Fin N) : 0 ≤ u j := by simpa [u,knot] using hm (Nat.zero_le j.val)
  have huv (j : Fin N) : u j ≤ v j := hm (Nat.le_succ j.val)
  have hv (j : Fin N) : v j ≤ 1 := (hlast ▸ hm (Nat.succ_le_of_lt j.isLt)).trans hT1.le
  have hdom (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) (z : ℝ) (hz : 0 ≤ z) :
      M4ActualGrid.F.real t z (Real.log R0) ≤ stepRate u v c t := by
    by_cases htT : t ≤ T
    · obtain ⟨j,hjL,hjR⟩ := knot_cover hT0 hN ht.1 htT
      have hsingle : c j ≤ stepRate u v c t := by
        have h := Finset.single_le_sum (s := Finset.univ)
          (f := fun i => c i*((if u i<t then 1 else 0)-(if v i<t then 1 else 0)))
          (fun i _ => by
            apply mul_nonneg (hC i)
            by_cases hi : v i < t
            · simp [hi,(huv i).trans_lt hi]
            · simp [hi]
              split <;> norm_num) (Finset.mem_univ j)
        simpa [stepRate,show u j<t from hjL,not_lt.mpr (show t≤v j from hjR)] using h
      exact (hrow j t ⟨hjL.le,hjR⟩ z hz).trans hsingle
    · have hzero := M4NativePayoffGrid67.zero_tail R0 hs hpoly t z
        ⟨le_of_lt (lt_of_not_ge htT),ht.2⟩ hz
      exact hzero.trans (stepRate_nonnegative u v c huv hC t)
  obtain ⟨hl,hu'⟩ := physical_m4_mixed_nearadd_range hs hpoly u v c hu huv hv hC hdom p hp
  have hc : (∑ j, c j * (v j - u j)) < Real.log 2 / 500 := hcost
  change mixedValue p ≤ baseline p + (∑ j, c j * (v j - u j)) at hu'
  exact ⟨hl, by linarith only [hu', hc]⟩

private theorem literal_upper_and_nonneg (p : I → ℝ) (hp : ∀ i, p i ∈ Icc (1/2:ℝ) 1) :
    mixedValue p ≤ baseline p + E ∧ 0 ≤ E := by
  obtain ⟨hs,hpoly⟩ := R0_spec
  let a : ℝ := Real.log R0
  let T : ℚ := 67/256
  have ha : 0 < a := Real.log_pos hs
  have hT0 : 0 < (T:ℝ) := by norm_num [T]
  have hT1 : (T:ℝ) < 1 := by norm_num [T]
  have hcast : (T:ℝ) = 67/256 := by norm_num [T]
  have hz (t : ℝ) (ht : t ∈ Ioo (T:ℝ) 1) : actualEnvelope a t = 0 :=
    envelope_zero_tail R0 hs hpoly t (by simpa only [hcast] using ht)
  have hzNative (t : ℝ) (ht : t ∈ Ioo (T:ℝ) 1) (z : ℝ) (hzz : 0 ≤ z) :
      M4ActualGrid.F.real t z a ≤ 0 :=
    M4NativePayoffGrid67.zero_tail R0 hs hpoly t z
      ⟨by simpa only [hcast] using ht.1.le,ht.2⟩ hzz
  have he : E = ∫ t in 0..1, actualEnvelope a t :=
    tex_integral_eq_actual a ha (T:ℝ) hT0.le hT1 hzNative
  have hcont := actualEnvelope_continuousOn ha hT1
  have hub := physical_mixed_literal_upper_of_prefix (actualEnvelope a) hs hpoly T hT0 hT1
    hcont (fun _ ht => actualEnvelope_nonneg ha (ht.2.trans_lt hT1)) hz
    (fun t ht z hzz => by
      unfold actualEnvelope
      exact le_csSup (actual_values_bdd ha ht.2) ⟨z,hzz,rfl⟩) p hp
  constructor
  · rw [he]
    exact hub
  · rw [he,integral_prefix_of_zero_tail (actualEnvelope a) (T:ℝ) hT0.le hT1.le hcont hz]
    exact intervalIntegral.integral_nonneg hT0.le
      (fun _ ht => actualEnvelope_nonneg ha (ht.2.trans_lt hT1))

private theorem log_two_le_rational : Real.log 2 ≤ (319/420:ℝ) := by
  have p : 0 < (6/5:ℝ) := by norm_num
  have q : 0 < (7/6:ℝ) := by norm_num
  have r : 0 < (8/7:ℝ) := by norm_num
  have s : 0 < (5/4:ℝ) := by norm_num
  have hh : Real.log 2 = Real.log (6/5) + Real.log (7/6) +
      Real.log (8/7) + Real.log (5/4) := by
    rw [show (2:ℝ) = (6/5)*(7/6)*(8/7)*(5/4) by norm_num,
      Real.log_mul (mul_pos (mul_pos p q) r).ne' s.ne',
      Real.log_mul (mul_pos p q).ne' r.ne', Real.log_mul p.ne' q.ne']
  have h1 := Real.log_le_sub_one_of_pos p
  have h2 := Real.log_le_sub_one_of_pos q
  have h3 := Real.log_le_sub_one_of_pos r
  have h4 := Real.log_le_sub_one_of_pos s
  linarith only [hh,h1,h2,h3,h4]

theorem platypus_v2_nearadd_manuscript_withProduct
    (p : I → ℝ) (hp : ∀ i, p i ∈ Icc (1/2:ℝ) 1) :
    baseline p ≤ mixedValue p ∧ mixedValue p ≤ baseline p + E ∧
    0 ≤ E ∧ E < (1561/1000000:ℝ) ∧ E/Real.log 2 < (113/50000:ℝ) ∧
    (∃ q : Option I → ℝ, ∃ hq : ∀ i, q i ∈ Set.Icc (0:ℝ) 1,
       (alignedProduct q leading).trace = 1 ∧
       coherent (reset p) (alignedProduct q leading) (alignedProduct_psd q leading hq) =
         baseline p) := by
  obtain ⟨hs,hpoly⟩ := R0_spec
  have hes : E < Real.log 2/500 := tex_integral_lt_point002_bits R0 hs hpoly
  have hnat : E < (1561/1000000:ℝ) := by
    linarith only [hes,log_two_le_rational]
  have hbit : E/Real.log 2 < (113/50000:ℝ) := by
    have hlog := Real.log_pos (by norm_num : (1:ℝ)<2)
    have hhalf : E/Real.log 2 < (1/500:ℝ) := by
      apply (div_lt_iff₀ hlog).2
      calc
        E < Real.log 2/500 := hes
        _ = (1/500:ℝ)*Real.log 2 := by ring
    exact hhalf.trans (by norm_num)
  obtain ⟨hu,hn⟩ := literal_upper_and_nonneg p hp
  exact ⟨(strict_range p hp).1,hu,hn,hnat,hbit,literal_baseline_product_witness p hp⟩

theorem platypus_v2_mixed_excess_lt_point002_bits
    (p : I → ℝ) (hp : ∀ i, p i ∈ Set.Icc (1/2:ℝ) 1) :
    (mixedValue p - baseline p) / Real.log 2 < (1:ℝ)/500 := by
  apply (div_lt_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))).2
  have h := (strict_range p hp).2
  linarith only [h]

#print axioms platypus_v2_nearadd_manuscript_withProduct
#print axioms platypus_v2_mixed_excess_lt_point002_bits
end PlatypusV2.M4LiteralIntegralHeadline

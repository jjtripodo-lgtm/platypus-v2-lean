module
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.UniformSpace.HeineCantor
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Tactic.FieldSimp
public import Lean.Elab.Tactic.Omega
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! Proof development for the named mathematical module.

 -/
@[expose] public section
namespace PlatypusV2.M4LiteralIntegralSchedule
open Set Finset MeasureTheory
open scoped Interval

noncomputable def knot (T : ℝ) (N k : ℕ) : ℝ := T * k/N

theorem knot_mono {T : ℝ} (hT : 0 ≤ T) (N : ℕ) : Monotone (knot T N) := by
  intro i j hij
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (by exact_mod_cast hij) hT) (by positivity)

theorem knot_delta (T : ℝ) (N k : ℕ) : knot T N (k+1) - knot T N k = T/N := by
  unfold knot
  push_cast
  ring

theorem knot_last (T : ℝ) {N : ℕ} (hN : N ≠ 0) : knot T N N = T := by
  unfold knot
  field_simp

/-- Half-open chronological cells (left,right] cover the complete prefix
except t=0, including every seam and the last endpoint. -/
theorem knot_cover {T t : ℝ} (hT : 0 < T) {N : ℕ} (hN : 0 < N)
    (ht : 0 < t) (htT : t ≤ T) :
    ∃ j : Fin N, knot T N j < t ∧ t ≤ knot T N (j.val+1) := by
  let x := t*(N:ℝ)/T
  let k := ⌈x⌉₊
  have hn : 0 < (N:ℝ) := by exact_mod_cast hN
  have hx : 0 < x := div_pos (mul_pos ht hn) hT
  have hxN : x ≤ N := (div_le_iff₀ hT).2 (by
    simpa [mul_comm] using mul_le_mul_of_nonneg_right htT hn.le)
  have hk1 : 0 < k := Nat.ceil_pos.mpr hx
  have hkN : k ≤ N := Nat.ceil_le.mpr hxN
  have hklo : (k:ℝ) < x+1 := Nat.ceil_lt_add_one hx.le
  have hkhi : x ≤ (k:ℝ) := Nat.le_ceil x
  let j : Fin N := ⟨k-1,by omega⟩
  have hj1 : j.val+1=k := by dsimp [j]; omega
  have hjval : (j.val:ℝ) = (k:ℝ)-1 := by
    change ((k-1:ℕ):ℝ) = _
    rw [Nat.cast_sub (show 1≤k by omega), Nat.cast_one]
  refine ⟨j,?_ ,?_⟩
  · have h := (lt_div_iff₀ hT).1 (show (j.val:ℝ) < x by rw [hjval]; linarith)
    exact (div_lt_iff₀ hn).2 (by simpa [knot,mul_comm] using h)
  · rw [hj1]
    have h := (div_le_iff₀ hT).1 hkhi
    exact (le_div_iff₀ hn).2 (by simpa [knot,mul_comm] using h)

variable (e : ℝ → ℝ) {T : ℝ}

/-- Exact integral accounting for caps lying at most δ above the envelope on
each closed cell. This is the important direction: **upper step cost ≤ E+δ**. -/
theorem grid_cost_le_integral_add {N : ℕ} (hN : 0 < N) (hT : 0 ≤ T)
    (he : ContinuousOn e (Icc 0 T)) (cap : Fin N → ℝ) (ε : ℝ)
    (hcap : ∀ j : Fin N, ∀ t ∈ Icc (knot T N j) (knot T N (j.val+1)), cap j ≤ e t+ε) :
    (∑ j : Fin N, cap j*(knot T N (j.val+1)-knot T N j)) ≤
      (∫ t in 0..T, e t) + T*ε := by
  have hlast := knot_last T (Nat.ne_of_gt hN)
  have hmono := knot_mono hT N
  let f := fun t => e t+ε
  have hf : ContinuousOn f (Icc 0 T) := he.add continuousOn_const
  have hi (k : ℕ) (hk : k<N) :
      IntervalIntegrable f volume (knot T N k) (knot T N (k+1)) := by
    have hsub : Icc (knot T N k) (knot T N (k+1)) ⊆ Icc 0 T := by
      intro t ht
      exact ⟨(by simpa [knot] using (hmono (Nat.zero_le k)).trans ht.1),
        ht.2.trans (by simpa only [hlast] using hmono (Nat.succ_le_of_lt hk))⟩
    exact (hf.mono hsub).intervalIntegrable_of_Icc (hmono (Nat.le_succ k))
  have hcell (j : Fin N) :
      cap j*(knot T N (j.val+1)-knot T N j) ≤
        ∫ t in knot T N j..knot T N (j.val+1), f t := by
    rw [mul_comm, ← smul_eq_mul, ← intervalIntegral.integral_const]
    exact intervalIntegral.integral_mono_on (hmono (Nat.le_succ j.val))
      intervalIntegrable_const (hi j.val j.isLt) (hcap j)
  have hsum := intervalIntegral.sum_integral_adjacent_intervals hi
  have hsum' :
      (∑ j : Fin N, ∫ t in knot T N j..knot T N (j.val+1), f t) = ∫ t in 0..T, f t := by
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => ∫ t in knot T N k..knot T N (k+1), f t)]
    simpa [show knot T N 0=0 by simp [knot],hlast] using hsum
  calc
    _ ≤ (∑ j : Fin N, ∫ t in knot T N j..knot T N (j.val+1), f t) :=
      Finset.sum_le_sum (fun j _ => hcell j)
    _ = ∫ t in 0..T, f t := hsum'
    _ = _ := by
      rw [intervalIntegral.integral_add
        (he.intervalIntegrable_of_Icc hT) intervalIntegrable_const]
      simp

/-- Rational heights and rational prefix knots, uniform on the compact prefix.
There is no assertion of uniform approximation of the payoff as t→1. -/
theorem exists_rational_prefix_cap (Tq : ℚ) (hT : 0 < (Tq:ℝ))
    (he : ContinuousOn e (Icc 0 (Tq:ℝ))) (hn : ∀ t ∈ Icc 0 (Tq:ℝ), 0 ≤ e t)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, 0 < N ∧ ∃ cap : Fin N → ℚ,
      (∀ j, 0 ≤ (cap j:ℝ)) ∧
      ∀ j : Fin N, ∀ t ∈ Icc (knot Tq N j) (knot Tq N (j.val+1)),
        e t ≤ (cap j:ℝ) ∧ (cap j:ℝ) ≤ e t + ε := by
  have hU := isCompact_Icc.uniformContinuousOn_of_continuous he
  obtain ⟨d,hd,hmod⟩ := Metric.uniformContinuousOn_iff.mp hU (ε/3) (by positivity)
  obtain ⟨N,hN⟩ := exists_nat_gt ((Tq:ℝ)/d+1)
  have hNr : 0 < (N:ℝ) := by have := div_pos hT hd; linarith
  have hNn : 0 < N := by exact_mod_cast hNr
  have hmesh : (Tq:ℝ)/N < d := (div_lt_iff₀ hNr).2 (by
    have h := (div_lt_iff₀ hd).1 (show (Tq:ℝ)/d < N by linarith)
    simpa [mul_comm] using h)
  have hl := knot_last (Tq:ℝ) (Nat.ne_of_gt hNn)
  have hm := knot_mono hT.le N
  have hL (j : Fin N) : knot Tq N j ∈ Icc 0 (Tq:ℝ) :=
    ⟨by simpa [knot] using hm (Nat.zero_le j.val),by simpa only [hl] using hm j.isLt.le⟩
  choose cap hcl hch using (fun j : Fin N =>
    exists_rat_btwn (show e (knot Tq N j)+ε/3 < e (knot Tq N j)+2*ε/3 by linarith))
  refine ⟨N,hNn,cap,fun j => by have := hn _ (hL j); linarith [hcl j],?_⟩
  intro j t ht
  have htr : t ∈ Icc 0 (Tq:ℝ) := ⟨(hL j).1.trans ht.1,
    ht.2.trans (by simpa only [hl] using hm (Nat.succ_le_of_lt j.isLt))⟩
  have hdist : dist t (knot Tq N j) < d := by
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
    have hc := knot_delta (Tq:ℝ) N j.val
    linarith only [ht.2,hc,hmesh]
  have hobs := hmod t htr (knot Tq N j) (hL j) hdist
  rw [Real.dist_eq, abs_lt] at hobs
  exact ⟨by linarith [hobs.2,hcl j],by linarith [hobs.1,hch j]⟩

/-- An open tail equal to zero contributes exactly nothing; no condition on
the endpoint value at 1 is required. -/
theorem integral_prefix_of_zero_tail (T : ℝ) (hT0 : 0 ≤ T) (hT1 : T ≤ 1)
    (he : ContinuousOn e (Icc 0 T)) (hz : ∀ t ∈ Ioo T 1, e t=0) :
    (∫ t in 0..1, e t) = ∫ t in 0..T, e t := by
  have hpre : IntervalIntegrable e volume 0 T := he.intervalIntegrable_of_Icc hT0
  have htail : IntervalIntegrable e volume T 1 :=
    (intervalIntegrable_const (c := (0:ℝ))).congr_uIoo
      (by intro x hx; simpa [uIoo_of_le hT1] using (hz x (by simpa [uIoo_of_le hT1] using hx)).symm)
  have hzint : (∫ t in T..1, e t)=0 := by
    have hu := intervalIntegral.integral_mono_on_of_le_Ioo hT1 htail
      (intervalIntegrable_const (c := (0:ℝ))) (fun x hx => (hz x hx).le)
    have hl := intervalIntegral.integral_mono_on_of_le_Ioo hT1
      (intervalIntegrable_const (c := (0:ℝ))) htail (fun x hx => (hz x hx).ge)
    simpa using le_antisymm hu hl
  rw [← intervalIntegral.integral_add_adjacent_intervals hpre htail, hzint, add_zero]

/-- A fully generic rational partition provider. Its cost approaches the
literal whole-horizon integral from above, with explicit additive loss. -/
theorem exists_rational_prefix_cap_with_cost (Tq : ℚ)
    (hT0 : 0 < (Tq:ℝ)) (hT1 : (Tq:ℝ) ≤ 1)
    (he : ContinuousOn e (Icc 0 (Tq:ℝ)))
    (hn : ∀ t ∈ Icc 0 (Tq:ℝ), 0 ≤ e t)
    (hz : ∀ t ∈ Ioo (Tq:ℝ) 1, e t = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, 0 < N ∧ ∃ cap : Fin N → ℚ,
      (∀ j, 0 ≤ (cap j:ℝ)) ∧
      (∀ j : Fin N, ∀ t ∈ Icc (knot Tq N j) (knot Tq N (j.val+1)),
        e t ≤ (cap j:ℝ)) ∧
      (∑ j : Fin N, (cap j:ℝ)*(knot Tq N (j.val+1)-knot Tq N j)) ≤
        (∫ t in 0..1, e t) + ε := by
  obtain ⟨N,hN,cap,hcap,hrow⟩ := exists_rational_prefix_cap e Tq hT0 he hn hε
  refine ⟨N,hN,cap,hcap,fun j t ht => (hrow j t ht).1,?_⟩
  have hc := grid_cost_le_integral_add e hN hT0.le he
    (fun j => (cap j:ℝ)) ε (fun j t ht => (hrow j t ht).2)
  have hp := integral_prefix_of_zero_tail e (Tq:ℝ) hT0.le hT1 he hz
  rw [← hp] at hc
  have hb : (Tq:ℝ) * ε ≤ ε := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hT1 hε.le
  linarith only [hc,hb]

#print axioms exists_rational_prefix_cap_with_cost
end PlatypusV2.M4LiteralIntegralSchedule

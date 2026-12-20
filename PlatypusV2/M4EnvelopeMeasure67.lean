module
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section
namespace PlatypusV2.M4EnvelopeMeasure67
open Set Finset MeasureTheory
open scoped Interval

theorem envelope_integral_le_cells67 (E : ℝ → ℝ) (cap : Fin 67 → ℝ)
    (hcont : ContinuousOn E (Icc 0 (67/256:ℝ)))
    (hz : ∀ t ∈ Ioo (67/256:ℝ) 1, E t = 0)
    (hrow : ∀ (j : Fin 67) t, t ∈
       Icc ((j.val:ℝ)/256) (((j.val:ℝ)+1)/256) → E t ≤ cap j) :
    (∫ t in 0..1, E t) ≤ (∑ j : Fin 67, cap j)/256 := by
  let T : ℝ := 67/256
  have hT0 : 0 ≤ T := by norm_num [T]
  have hT1 : T < 1 := by norm_num [T]
  have hpre : IntervalIntegrable E volume 0 T := hcont.intervalIntegrable_of_Icc hT0
  have hc0 : IntervalIntegrable (fun _ : ℝ => (0:ℝ)) volume T 1 :=
    intervalIntegrable_const
  have htail := hc0.congr_uIoo (show EqOn (fun _ : ℝ => (0:ℝ)) E (uIoo T 1) from by
    intro t ht
    exact (hz t (by simpa [uIoo_of_le hT1.le] using ht)).symm)
  have htz : (∫ t in T..1, E t) = 0 := by
    have hl := intervalIntegral.integral_mono_on_of_le_Ioo hT1.le htail hc0
      (fun t ht => (hz t ht).le)
    have hr := intervalIntegral.integral_mono_on_of_le_Ioo hT1.le hc0 htail
      (fun t ht => (hz t ht).ge)
    simp only [intervalIntegral.integral_const, smul_zero] at hl hr
    exact le_antisymm hl hr
  change (∫ t in 0..1, E t) ≤ _
  rw [← intervalIntegral.integral_add_adjacent_intervals hpre htail, htz, add_zero]
  let node : ℕ → ℝ := fun k => (k:ℝ)/256
  have hint (k : ℕ) (hk : k<67) :
      IntervalIntegrable E volume (node k) (node (k+1)) := by
    have hle : node k ≤ node (k+1) := by
      dsimp [node]
      push_cast
      linarith
    have hsub : Icc (node k) (node (k+1)) ⊆ Icc 0 T := by
      intro t ht
      have hn0 : 0 ≤ node k := by dsimp [node]; positivity
      have hn1 : node (k+1) ≤ T := by
        have h : (k:ℝ) + 1 ≤ 67 := by exact_mod_cast Nat.succ_le_of_lt hk
        dsimp [node,T]
        push_cast
        linarith
      exact ⟨hn0.trans ht.1,ht.2.trans hn1⟩
    exact (hcont.mono hsub).intervalIntegrable_of_Icc hle
  have hc (j : Fin 67) :
      (∫ t in node j..node (j.val+1), E t) ≤ cap j / 256 := by
    have hj : node j ≤ node (j.val+1) := by
      dsimp [node]
      push_cast
      linarith
    have hcell (t : ℝ) (ht : t ∈ Icc (node j) (node (j.val+1))) : E t ≤ cap j := by
      exact hrow j t (by simpa [node,Nat.cast_add] using ht)
    have hx := intervalIntegral.integral_mono_on hj (hint j j.isLt)
      (intervalIntegrable_const (c := cap j)) hcell
    rw [intervalIntegral.integral_const] at hx
    have hlen : node (j.val+1)-node j = 1/256 := by
      dsimp [node]
      push_cast
      ring
    rw [hlen,smul_eq_mul] at hx
    simpa [div_eq_mul_inv,mul_comm] using hx
  have hsum := intervalIntegral.sum_integral_adjacent_intervals hint
  have hsum' : (∑ j : Fin 67, ∫ t in node j..node (j.val+1), E t) = ∫ t in 0..T, E t := by
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => ∫ t in node k..node (k+1), E t)]
    simpa [node,T] using hsum
  rw [← hsum',div_eq_mul_inv, Finset.sum_mul]
  exact Finset.sum_le_sum (fun j _ => by simpa only [div_eq_mul_inv] using hc j)



#print axioms envelope_integral_le_cells67
end PlatypusV2.M4EnvelopeMeasure67

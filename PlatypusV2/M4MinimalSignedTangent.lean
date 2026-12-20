module

public import Mathlib.Analysis.Complex.Exponential

@[expose] public section

namespace PlatypusV2.M4MinimalSignedTangent

theorem exp_loss_le (u : ℝ) : 1-Real.exp (-u) ≤ u := by
  have h : 1-u ≤ Real.exp (-u) := by
    rw [sub_eq_add_neg,add_comm]
    exact Real.add_one_le_exp (-u)
  simpa only [sub_sub_cancel] using sub_le_sub_left h (1:ℝ)

theorem exp_loss_lt (u : ℝ) (hu : u ≠ 0) : 1-Real.exp (-u) < u := by
  have h : 1-u < Real.exp (-u) := by
    rw [sub_eq_add_neg,add_comm]
    exact Real.add_one_lt_exp (neg_ne_zero.mpr hu)
  simpa only [sub_sub_cancel] using sub_lt_sub_left h (1:ℝ)

theorem signed_mul_le {u c : ℝ} (h : (c ≤ 1 ∧ 0 ≤ u) ∨ (1 ≤ c ∧ u ≤ 0)) :
    c*(1-Real.exp (-u)) ≤ 1-Real.exp (-u) := by
  rcases h with h | h
  · have hz := Real.exp_le_exp.mpr (neg_nonpos.mpr h.2)
    rw [Real.exp_zero] at hz
    simpa only [one_mul] using mul_le_mul_of_nonneg_right h.1 (sub_nonneg.mpr hz)
  · have hz := Real.exp_le_exp.mpr (neg_nonneg.mpr h.2)
    rw [Real.exp_zero] at hz
    simpa only [one_mul] using mul_le_mul_of_nonpos_right h.1 (sub_nonpos.mpr hz)

theorem time_nonpos {r s c : ℝ} (hr : 0 < r)
    (h : (c ≤ 1 ∧ 0 ≤ s) ∨ (1 ≤ c ∧ s ≤ 0)) :
    -s+c/r*(1-Real.exp (-(r*s))) ≤ 0 := by
  have h' : (c ≤ 1 ∧ 0 ≤ r*s) ∨ (1 ≤ c ∧ r*s ≤ 0) :=
    h.elim (fun h => Or.inl ⟨h.1,mul_nonneg hr.le h.2⟩)
      (fun h => Or.inr ⟨h.1,mul_nonpos_of_nonneg_of_nonpos hr.le h.2⟩)
  have hq : c*(1-Real.exp (-(r*s)))/r ≤ s := (div_le_iff₀ hr).2
    (by simpa only [mul_comm r s] using (signed_mul_le h').trans (exp_loss_le (r*s)))
  rw [div_mul_eq_mul_div₀]
  calc
    _ ≤ -s+s := add_le_add_right hq _
    _ = 0 := neg_add_cancel s

theorem time_strict {r s c : ℝ} (hr : 0 < r) (hs : s ≠ 0)
    (h : (c ≤ 1 ∧ 0 ≤ s) ∨ (1 ≤ c ∧ s ≤ 0)) :
    -s+c/r*(1-Real.exp (-(r*s))) < 0 := by
  have h' : (c ≤ 1 ∧ 0 ≤ r*s) ∨ (1 ≤ c ∧ r*s ≤ 0) :=
    h.elim (fun h => Or.inl ⟨h.1,mul_nonneg hr.le h.2⟩)
      (fun h => Or.inr ⟨h.1,mul_nonpos_of_nonneg_of_nonpos hr.le h.2⟩)
  have hq : c*(1-Real.exp (-(r*s)))/r < s := (div_lt_iff₀ hr).2
    (by simpa only [mul_comm r s] using
      (signed_mul_le h').trans_lt (exp_loss_lt (r*s) (mul_ne_zero hr.ne' hs)))
  rw [div_mul_eq_mul_div₀]
  calc
    _ < -s+s := add_lt_add_right hq _
    _ = 0 := neg_add_cancel s

#print axioms time_nonpos
#print axioms time_strict
end PlatypusV2.M4MinimalSignedTangent

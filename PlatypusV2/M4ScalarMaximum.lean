module
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
@[expose] public section
namespace PlatypusV2.M4ScalarMaximum

noncomputable def profile (r : ℝ) : ℝ := (r ^ 3 + 3 * r) / (r ^ 3 + 2)

/-- The exact scalar envelope from the M4 one-use lemma. -/
theorem profile_gap {s r : ℝ} (hs : s ^ 3 = s ^ 2 + 1) (hr : 1 ≤ r) :
    s - profile r = (s - 1) * (r - s)^2 * (r + 2*s) / (r^3+2) := by
  have hrn : 0 ≤ r := by linarith
  have hd : 0 < r^3+2 := by positivity
  have h₁ : (s-1)*s^2 = 1 := by nlinarith
  have h₂ : (s-1)*s^3 = s := by
    calc
      (s-1)*s^3 = ((s-1)*s^2)*s := by ring
      _ = s := by rw [h₁, one_mul]
  unfold profile
  field_simp [hd.ne']
  linear_combination 3*r*h₁ - 2*h₂

theorem profile_maximum_at_plastic_root {s r : ℝ}
    (hs₀ : 1 < s) (hs : s ^ 3 = s ^ 2 + 1) (hr : 1 ≤ r) :
    profile r ≤ s ∧ (profile r = s ↔ r = s) := by
  have hs0 : 0 < s := by linarith
  have hrp : 0 < r + 2*s := by linarith
  have hrn : 0 ≤ r := by linarith
  have hd : 0 < r^3+2 := by positivity
  have hpos : 0 < s-1 := by linarith
  have hg := profile_gap hs hr
  constructor
  · have : 0 ≤ (s - 1) * (r - s)^2 * (r + 2*s) / (r^3+2) := by positivity
    linarith
  · constructor
    · intro h
      by_contra hn
      have hsq : 0 < (r-s)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hn)
      have hh : 0 < (s - 1) * (r - s)^2 * (r + 2*s) / (r^3+2) := by positivity
      linarith
    · rintro rfl
      simp at hg
      linarith

theorem exists_plastic_root : ∃ s : ℝ, 1 < s ∧ s < 2 ∧ s ^ 3 = s ^ 2 + 1 := by
  let f := fun s : ℝ => s^3 - s^2 - 1
  have hc : Continuous f := by dsimp [f]; fun_prop
  have h01 : (0 : ℝ) ∈ Set.Icc (f 1) (f 2) := by norm_num [f]
  obtain ⟨s, hs, hz⟩ := intermediate_value_Icc (show (1:ℝ) ≤ 2 by norm_num)
    hc.continuousOn h01
  change s^3 - s^2 - 1 = 0 at hz
  have hs1 : s ≠ 1 := by intro he; subst s; norm_num at hz
  have hs2 : s ≠ 2 := by intro he; subst s; norm_num at hz
  exact ⟨s, lt_of_le_of_ne hs.1 (Ne.symm hs1), lt_of_le_of_ne hs.2 hs2, by linarith⟩

theorem unique_scalar_maximum :
    ∃! s : ℝ, 1 < s ∧ s^3 = s^2+1 ∧
      ∀ r : ℝ, 1 ≤ r → profile r ≤ profile s ∧ (profile r = profile s ↔ r = s) := by
  obtain ⟨s, hs, _, hpoly⟩ := exists_plastic_root
  have hself := ((profile_maximum_at_plastic_root hs hpoly hs.le).2).2 rfl
  refine ⟨s, ⟨hs, hpoly, ?_⟩, ?_⟩
  · intro r hr
    rw [hself]
    exact profile_maximum_at_plastic_root hs hpoly hr
  · intro t ht
    have htself := ((profile_maximum_at_plastic_root ht.1 ht.2.1 ht.1.le).2).2 rfl
    have hts := ht.2.2 s hs.le
    have hst := profile_maximum_at_plastic_root hs hpoly ht.1.le
    rw [hself, htself] at hts
    exact hst.2.mp (by linarith [hts.1, hst.1])

#print axioms exists_plastic_root
#print axioms unique_scalar_maximum
#print axioms profile_gap
#print axioms profile_maximum_at_plastic_root
end PlatypusV2.M4ScalarMaximum

module
public import PlatypusV2.M4ReferenceSlope
public import PlatypusV2.M4ReferenceMixing

@[expose] public section

namespace PlatypusV2.M4ProfileMixing
open Set Finset PlatypusV2.M4ReferenceSlope PlatypusV2.M4ReferenceMixing PlatypusV2.M4QutritProfile

theorem normalized_qutrit_profile_mixing {J : Type*} [Fintype J]
    (m u : J → ℝ) (hm : ∀ j, 0 < m j) (hM : ∑ j, m j = 1)
    (hu : ∀ j, u j ∈ Ioc (0:ℝ) 1) :
    profile (∑ j,m j*u j) ≤ mixingEntropy m + ∑ j,m j*profile (u j) := by
  classical
  have hFloor (s : Finset J) : ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ j ∈ s, c ≤ u j := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1,zero_lt_one,le_rfl,by simp⟩
    | @insert i s hi ih =>
      obtain ⟨c,hc,hc1,hcu⟩ := ih
      refine ⟨min c (u i),lt_min hc (hu i).1,(min_le_left _ _).trans hc1,?_⟩
      intro j hj
      rcases mem_insert.mp hj with rfl|hs
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (hcu j hs)
  obtain ⟨c,hc,hc1,hcu⟩ := hFloor univ
  have hFloor' (j : J) : c ≤ u j := hcu j (mem_univ j)
  have hμ : c ≤ ∑ j,m j*u j := by
    calc
      c = ∑ j,m j*c := by rw [← sum_mul,hM,one_mul]
      _ ≤ ∑ j,m j*u j := sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hFloor' j) (hm j).le)
  let F := fun t : ℝ => profile (max c t)
  have hfmono : Monotone F :=
    fun _ _ h => fQ_monotone (div_le_div_of_nonneg_right (max_le_max_left _ h) (by norm_num))
  have hfLip : ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, x ≤ y → F y - F x ≤ 2*(y-x) := by
    intro x hx y hy hxy
    have hmx : max c x ∈ Ioc (0:ℝ) 1 := ⟨hc.trans_le (le_max_left _ _),max_le hc1 hx.2⟩
    have hmy : max c y ∈ Ioc (0:ℝ) 1 := ⟨hc.trans_le (le_max_left _ _),max_le hc1 hy.2⟩
    have h := profile_two_lipschitz_positive hmx hmy (max_le_max_left _ hxy)
    have hh : max c y - max c x ≤ y-x := by
      rcases le_total c x with h₀ | h₀
      · rw [max_eq_right h₀,max_eq_right (h₀.trans hxy)]
      · rw [max_eq_left h₀]
        rcases le_total c y with h₁ | h₁
        · rw [max_eq_right h₁]
          linarith
        · rw [max_eq_left h₁]
          linarith
    exact h.trans (mul_le_mul_of_nonneg_left hh (by norm_num))
  have h := reference_entropy_pays_jensen m u hm hM (fun j => ⟨(hu j).1.le,(hu j).2⟩)
    F (hfmono.monotoneOn _) hfLip
  simpa only [F,max_eq_right hμ,max_eq_right (hFloor' _)] using h

#print axioms normalized_qutrit_profile_mixing
end PlatypusV2.M4ProfileMixing

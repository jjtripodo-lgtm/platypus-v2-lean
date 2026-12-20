module
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

namespace PlatypusV2.M4SlackClock
open Set

/-- Continuity glues local antitonicity across all the corners of a
finite interval envelope. The derivative may fail at every corner. -/
theorem finite_corner_decrease (K : Finset ℝ) (f : ℝ → ℝ) {a b : ℝ}
    (hab : a ≤ b) (hc : ContinuousOn f (Icc a b))
    (hd : ∀ x ∈ Ioo a b, x ∉ K → ∃ d ≤ 0, HasDerivAt f d x) :
    f b ≤ f a := by
  classical
  induction K using Finset.induction_on generalizing a b with
    | empty =>
      apply (antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b) hc
        (f' := deriv f) ?_ ?_) (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
      · intro x hx
        rw [interior_Icc] at hx
        obtain ⟨d,_,hh⟩ := hd x hx (by simp)
        rw [hh.deriv]
        exact hh.hasDerivWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        obtain ⟨d,hd,hh⟩ := hd x hx (by simp)
        rwa [hh.deriv]
    | @insert z K hz ih =>
      by_cases haz : a < z
      · by_cases hzb : z < b
        · have hl := ih (a := a) (b := z) haz.le (hc.mono (Icc_subset_Icc le_rfl hzb.le))
            (fun x hx hxK => hd x ⟨hx.1,hx.2.trans hzb⟩ (by
              simpa [hx.2.ne] using hxK))
          have hr := ih (a := z) (b := b) hzb.le (hc.mono (Icc_subset_Icc haz.le le_rfl))
            (fun x hx hxK => hd x ⟨haz.trans hx.1,hx.2⟩ (by
              simpa [hx.1.ne'] using hxK))
          exact hr.trans hl
        · exact ih hab hc (fun x hx hxK => hd x hx (by
            simpa [ne_of_lt (hx.2.trans_le (le_of_not_gt hzb))] using hxK))
      · exact ih hab hc (fun x hx hxK => hd x hx (by
          simpa [ne_of_gt ((le_of_not_gt haz).trans_lt hx.1)] using hxK))

#print axioms finite_corner_decrease
end PlatypusV2.M4SlackClock

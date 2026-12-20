module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

namespace PlatypusV2.M4Envelope
open Set

/-- If the nonnegative derivative-test set is interval-convex, then before any
point in it the payoff is bounded by one of the two endpoints. This does not
identify an interior root and allows the test to be undefined at zero. -/
theorem left_max (f s : ℝ → ℝ) {a x : ℝ} (hax : x ≤ a) (hx : 0 ≤ x)
    (hS : 0 ≤ s a) (hc : ContinuousOn f (Icc 0 a))
    (hd : ∀ u ∈ Ioo 0 a, DifferentiableAt ℝ f u)
    (hpos : ∀ u ∈ Ioo 0 a, 0 ≤ s u → 0 ≤ deriv f u)
    (hneg : ∀ u ∈ Ioo 0 a, s u ≤ 0 → deriv f u ≤ 0)
    (hconv : ∀ u v z : ℝ, 0 < u → u ≤ v → v ≤ z →
      0 ≤ s u → 0 ≤ s z → 0 ≤ s v) :
    f x ≤ max (f 0) (f a) := by
  rcases hx.eq_or_lt with h0|hx0
  · rw [← h0]
    exact le_max_left _ _
  by_cases hs : 0 ≤ s x
  · have hM := monotoneOn_of_deriv_nonneg (convex_Icc x a)
      (hc.mono (Icc_subset_Icc_left hx))
      (fun u hu => by
        have hu' : x < u ∧ u < a := by simpa only [interior_Icc,mem_Ioo] using hu
        exact (hd u ⟨hx0.trans hu'.1,hu'.2⟩).differentiableWithinAt)
      (fun u hu => by
        have hu' : x < u ∧ u < a := by simpa only [interior_Icc,mem_Ioo] using hu
        exact hpos u ⟨hx0.trans hu'.1,hu'.2⟩ (hconv _ _ _ hx0 hu'.1.le hu'.2.le hs hS))
    exact (hM ⟨le_rfl,hax⟩ ⟨hax,le_rfl⟩ hax).trans (le_max_right _ _)
  · have hM := antitoneOn_of_deriv_nonpos (convex_Icc 0 x)
      (hc.mono (Icc_subset_Icc le_rfl hax))
      (fun u hu => by
        have hu' : 0 < u ∧ u < x := by simpa only [interior_Icc,mem_Ioo] using hu
        exact (hd u ⟨hu'.1,hu'.2.trans_le hax⟩).differentiableWithinAt)
      (fun u hu => by
        have hu' : 0 < u ∧ u < x := by simpa only [interior_Icc,mem_Ioo] using hu
        have hsu : s u ≤ 0 := by
          by_contra! h
          exact hs (hconv _ _ _ hu'.1 hu'.2.le hax h.le hS)
        exact hneg u ⟨hu'.1,hu'.2.trans_le hax⟩ hsu)
    exact (hM ⟨le_rfl,hx⟩ ⟨hx,le_rfl⟩ hx).trans (le_max_left _ _)

/-- A strict negative right guard after a point in the nonnegative test set
forces nonpositive derivative on the entire right half-line. -/
theorem right_guard (f s : ℝ → ℝ) {a b x : ℝ} (ha : 0 < a)
    (hab : a ≤ b) (hbx : b ≤ x)
    (hA : 0 ≤ s a) (hB : s b < 0)
    (hc : ContinuousOn f (Ici b))
    (hd : ∀ u ∈ Ioi b, DifferentiableAt ℝ f u)
    (hneg : ∀ u ∈ Ioi b, s u ≤ 0 → deriv f u ≤ 0)
    (hconv : ∀ u v z : ℝ, 0 < u → u ≤ v → v ≤ z →
      0 ≤ s u → 0 ≤ s z → 0 ≤ s v) :
    f x ≤ f b := by
  have hM := antitoneOn_of_deriv_nonpos (convex_Ici b) hc
    (fun u hu => by
      have hu' : b < u := by simpa only [interior_Ici,mem_Ioi] using hu
      exact (hd u hu').differentiableWithinAt)
    (fun u hu => by
      have hu' : b < u := by simpa only [interior_Ici,mem_Ioi] using hu
      have hsu : s u ≤ 0 := by
        by_contra! h
        exact (not_le_of_gt hB) (hconv _ _ _ ha hab hu'.le hA h.le)
      exact hneg u hu' hsu)
  exact hM (mem_Ici.mpr le_rfl) (mem_Ici.mpr hbx) hbx

/-- On a nested family of right half-lines, a fixed-x time derivative bound
transports any certified upper envelope forward without selecting a maximizer. -/
theorem right_bound_transport (f : ℝ → ℝ → ℝ) (w : ℝ → ℝ) {t₀ t₁ B : ℝ}
    (ht : t₀ ≤ t₁) (hw : MonotoneOn w (Icc t₀ t₁))
    (hD : ∀ u ∈ Icc t₀ t₁, ∀ x, w u ≤ x →
      ∃ d : ℝ, HasDerivAt (fun t => f t x) d u ∧ d ≤ 0)
    (hB : ∀ x, w t₀ ≤ x → f t₀ x ≤ B)
    {x : ℝ} (hx : w t₁ ≤ x) : f t₁ x ≤ B := by
  have hRight : ∀ u ∈ Icc t₀ t₁, w u ≤ x :=
    fun u hu => (hw hu ⟨ht,le_rfl⟩ hu.2).trans hx
  have h := antitoneOn_of_deriv_nonpos (convex_Icc t₀ t₁)
    (fun u hu => let ⟨_,hh,_⟩ := hD u hu x (hRight u hu);
      hh.continuousAt.continuousWithinAt)
    (fun u hu => let ⟨_,hh,_⟩ := hD u (interior_subset hu) x (hRight u (interior_subset hu));
      hh.differentiableAt.differentiableWithinAt)
    (fun u hu => by
      obtain ⟨d,hh,hd⟩ := hD u (interior_subset hu) x (hRight u (interior_subset hu))
      simpa only [hh.deriv] using hd)
  exact (h ⟨le_rfl,ht⟩ ⟨ht,le_rfl⟩ ht).trans (hB x (hRight t₀ ⟨le_rfl,ht⟩))

#print axioms right_bound_transport
#print axioms left_max
#print axioms right_guard
end PlatypusV2.M4Envelope

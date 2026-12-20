module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace PlatypusV2.M4CompactCertificate
open Set

theorem upper_from_midpoint {f d : ℝ → ℝ} {a b U M x : ℝ}
    (hab : a ≤ b)
    (hd : ∀ z ∈ Icc a b, HasDerivAt f (d z) z)
    (hM : ∀ z ∈ Icc a b, |d z| ≤ M)
    (hU : f ((a+b)/2) ≤ U)
    (hx : x ∈ Icc a b) :
    f x ≤ U + ((b-a)/2)*M := by
  let c := (a+b)/2
  have hc : c ∈ Icc a b := ⟨by dsimp [c]; linarith, by dsimp [c]; linarith⟩
  have hM₀ : 0 ≤ M := (abs_nonneg _).trans (hM c hc)
  have hdist : |x-c| ≤ (b-a)/2 := by
    apply abs_le.2
    constructor <;> dsimp [c] <;> linarith [hx.1, hx.2]
  have hmv := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z hz => (hd z hz).hasDerivWithinAt)
    (fun z hz => (Real.norm_eq_abs _).symm ▸ hM z hz) hc hx
  simp only [Real.norm_eq_abs] at hmv
  have hmul := mul_le_mul_of_nonneg_left hdist hM₀
  dsimp [c] at *
  linarith [le_abs_self (f x - f ((a+b)/2))]

#print axioms upper_from_midpoint
end PlatypusV2.M4CompactCertificate

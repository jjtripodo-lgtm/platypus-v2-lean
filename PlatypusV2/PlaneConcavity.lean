module
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

@[expose] public section

open Set
namespace PlatypusV2.PlaneConcavity

/-- The manuscript's J, using binary entropy symmetry. Here c = 1 - β and s is
the inside reset entropy. -/
noncomputable def J (c s x : ℝ) : ℝ :=
  Real.binEntropy x + x*s - Real.binEntropy (c*x)

noncomputable def Jprime (c s x : ℝ) : ℝ :=
  Real.log (1-x) - Real.log x + s -
    (Real.log (1-c*x) - Real.log (c*x))*c

theorem J_continuous (c s : ℝ) : Continuous (J c s) := by
  unfold J
  exact (Real.binEntropy_continuous.add (continuous_id.mul continuous_const)).sub
    (Real.binEntropy_continuous.comp (continuous_const.mul continuous_id))

theorem J_concave {c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1) (s : ℝ) :
    ConcaveOn ℝ (Icc 0 1) (J c s) := by
  rcases hc.eq_or_lt with hc0 | hc0
  · subst c
    have hf : ConcaveOn ℝ (Icc 0 1) (fun x : ℝ => x*s) := by
      refine ⟨convex_Icc _ _, ?_⟩
      intro x y _ _ a b _ _ _
      simp only [smul_eq_mul]
      apply le_of_eq
      ring
    convert Real.strictConcave_binEntropy.concaveOn.add hf using 1
    funext z
    simp [J]
  let d₂ := fun x : ℝ =>
    ((-1)/(1-x) - 1/x) - (((-c)/(1-c*x) - c/(c*x))*c)
  have hdom : interior (Icc (0:ℝ) 1) = Ioo 0 1 := interior_Icc
  refine concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc _ _)
    (J_continuous c s).continuousOn (f' := Jprime c s) (f'' := d₂) ?_ ?_ ?_
  · intro x hx
    rw [hdom] at hx
    obtain ⟨hx0,hx1⟩ := hx
    have hcx0 : 0 < c*x := mul_pos hc0 hx0
    have hcx1 : c*x < 1 := (mul_le_of_le_one_left hx0.le hc').trans_lt hx1
    have hd : HasDerivAt (fun x : ℝ => c*x) c x := by
      simpa using (hasDerivAt_id x).const_mul c
    have he : HasDerivAt (fun x : ℝ => x*s) s x := by
      simpa using (hasDerivAt_id x).mul_const s
    have hb₁ := Real.hasDerivAt_binEntropy hx0.ne' hx1.ne
    have hb₂ := (Real.hasDerivAt_binEntropy hcx0.ne' hcx1.ne).comp x hd
    exact ((hb₁.add he).sub hb₂).hasDerivWithinAt
  · intro x hx
    rw [hdom] at hx
    obtain ⟨hx0,hx1⟩ := hx
    have hcx0 : 0 < c*x := mul_pos hc0 hx0
    have hcx1 : c*x < 1 := (mul_le_of_le_one_left hx0.le hc').trans_lt hx1
    have dx : HasDerivAt (fun y : ℝ => 1-y) (-1) x := by
      convert (hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id x) using 1
      · rfl
      · ring
    have dc : HasDerivAt (fun y : ℝ => c*y) c x := by
      simpa using (hasDerivAt_id x).const_mul c
    have dy : HasDerivAt (fun y : ℝ => 1-c*y) (-c) x := by
      convert (hasDerivAt_const x (1:ℝ)).sub dc using 1 ; simp
    have h1 := dx.log (sub_ne_zero.mpr hx1.ne')
    have h2 := (hasDerivAt_id x).log hx0.ne'
    have h3 := dy.log (sub_ne_zero.mpr hcx1.ne')
    have h4 := dc.log hcx0.ne'
    have hh := (((h1.sub h2).add_const s).sub ((h3.sub h4).mul_const c))
    convert hh.hasDerivWithinAt (s := Ioo 0 1) using 1
    · rfl
    · rfl
  · intro x hx
    rw [hdom] at hx
    obtain ⟨hx0,hx1⟩ := hx
    have hcx0 : 0 < c*x := mul_pos hc0 hx0
    have hcx1 : c*x < 1 := (mul_le_of_le_one_left hx0.le hc').trans_lt hx1
    have h1 : 0 < 1-x := sub_pos.mpr hx1
    have h2 : 0 < 1-c*x := sub_pos.mpr hcx1
    have hformula : d₂ x = -(1-c)/(x*(1-x)*(1-c*x)) := by
      dsimp [d₂]
      field_simp [hx0.ne',h1.ne',h2.ne',hc0.ne',hcx0.ne', show 1-x*c ≠ 0 by rw [mul_comm x c]; exact h2.ne']
      ring
    rw [hformula]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sub_nonneg.mpr hc')) (by positivity)

theorem J_flag_aggregation {Y : Type*} [Fintype Y] {c : ℝ}
    (hc : 0 ≤ c) (hc' : c ≤ 1) (s : ℝ) (q a : Y → ℝ)
    (hq : ∀ y, 0 ≤ q y) (ha : ∀ y, a y ∈ Icc 0 1)
    (hz : 0 < ∑ y, q y) :
    (∑ y, q y * J c s (a y)) ≤
      (∑ y, q y) * J c s ((∑ y, q y * a y) / (∑ y, q y)) := by
  let z := ∑ y, q y
  let w := fun y => q y/z
  have hw : ∀ y, 0 ≤ w y := fun y => div_nonneg (hq y) hz.le
  have hw1 : ∑ y, w y = 1 := by
    simp only [w, ← Finset.sum_div]
    exact div_self hz.ne'
  have h := (J_concave hc hc' s).le_map_sum (t := Finset.univ) (w := w) (p := a)
    (fun y _ => hw y) hw1 (fun y _ => ha y)
  have hm := mul_le_mul_of_nonneg_left h hz.le
  have hs (f : Y → ℝ) : (∑ y, w y • f y) = (∑ y, q y*f y)/z := by
    simp_rw [smul_eq_mul, w, div_mul_eq_mul_div, ← Finset.sum_div]
  rw [hs, hs] at hm
  rw [mul_div_cancel₀ _ hz.ne'] at hm
  exact hm

/-- Last step of the common-plane proof: from the flagwise qubit bounds and
the two exact physical flag marginals to a sum of singleton objectives. This
does not assert that a matrix sector flag decomposition has been established. -/
theorem plane_sum_from_flagwise_bounds
    {Y I : Type*} [Fintype Y] [Fintype I]
    (q : Y → ℝ) (inside : I → Y → ℝ) (a : I → Y → ℝ)
    (c s lam p : I → ℝ) (Ic : ℝ)
    (hq : ∀ y, 0 ≤ q y) (hi : ∀ i y, 0 ≤ inside i y)
    (ha : ∀ i y, a i y ∈ Icc 0 1)
    (hc : ∀ i, 0 ≤ c i) (hc' : ∀ i, c i ≤ 1)
    (hz : ∀ i, 0 < 1-(1-lam i)*p i)
    (hmass : ∀ i, (∑ y, q y*inside i y) = 1-(1-lam i)*p i)
    (hpost : ∀ i, (∑ y, (q y*inside i y)*a i y) = lam i*p i)
    (hupper : Ic ≤ ∑ y, ∑ i, (q y*inside i y)*J (c i) (s i) (a i y)) :
    Ic ≤ ∑ i, (1-(1-lam i)*p i) *
      J (c i) (s i) (lam i*p i/(1-(1-lam i)*p i)) := by
  refine hupper.trans ?_
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro i _
  have h := J_flag_aggregation (hc i) (hc' i) (s i)
    (fun y => q y*inside i y) (a i)
    (fun y => mul_nonneg (hq y) (hi i y)) (ha i) (by rw [hmass]; exact hz i)
  simpa only [hmass,hpost] using h

#print axioms J_flag_aggregation
#print axioms plane_sum_from_flagwise_bounds
#print axioms J_concave
end PlatypusV2.PlaneConcavity

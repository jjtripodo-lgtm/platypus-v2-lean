module
public import PlatypusV2.PlaneConcavity
public import PlatypusV2.PlaneFlagMass

@[expose] public section

open BigOperators
namespace PlatypusV2.PlanePosterior
open PlaneFlagMass PlaneConcavity
variable {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K]

noncomputable def q (m : K → ℝ) (lam : I → ℝ) (act : K → I → Bool) (y : I → Bool) :=
  ∑ a, joint m lam act a y

noncomputable def num (m : K → ℝ) (lam : I → ℝ) (act : K → I → Bool) (i : I) (y : I → Bool) :=
  ∑ a, if y i && !(act a i) then joint m lam act a y else 0

noncomputable def alpha (m : K → ℝ) (lam : I → ℝ) (act : K → I → Bool) (i : I) (y : I → Bool) :=
  num m lam act i y / q m lam act y

noncomputable def mark (i : I) (y : I → Bool) : ℝ := if y i then 1 else 0

omit [DecidableEq I] in
theorem kernel_nonneg {lam : I → ℝ} (hl : ∀ i, 0 ≤ lam i) (hl' : ∀ i, lam i ≤ 1)
    (act : I → Bool) (y : I → Bool) : 0 ≤ kernel lam act y := by
  unfold kernel
  refine Finset.prod_nonneg fun i _ => ?_
  cases ha : act i <;> cases hy : y i <;> simp [localWeight,hl i,hl' i]

omit [DecidableEq I] in
theorem posterior_bounds (m : K → ℝ) (lam : I → ℝ) (act : K → I → Bool)
    (hm : ∀ a, 0 ≤ m a) (hl : ∀ i, 0 ≤ lam i) (hl' : ∀ i, lam i ≤ 1) (i : I) (y : I → Bool) :
    0 ≤ num m lam act i y ∧ num m lam act i y ≤ q m lam act y := by
  have hj a : 0 ≤ joint m lam act a y := mul_nonneg (hm a) (kernel_nonneg hl hl' _ _)
  constructor
  · exact Finset.sum_nonneg (fun a _ => by split <;> simp [hj])
  · exact Finset.sum_le_sum (fun a _ => by split <;> simp [hj])

theorem physical_flag_sum_bound
    (m : K → ℝ) (hm : ∀ a, 0 ≤ m a) (hm1 : ∑ a, m a = 1)
    (lam c s : I → ℝ) (hl : ∀ i, 0 < lam i) (hl' : ∀ i, lam i ≤ 1)
    (hc : ∀ i, 0 ≤ c i) (hc' : ∀ i, c i ≤ 1)
    (act : K → I → Bool) (Ic : ℝ)
    (hupper : Ic ≤ ∑ y : I → Bool, ∑ i, (q m lam act y*mark i y) *
        J (c i) (s i) (alpha m lam act i y)) :
    let p := inactive m act
    Ic ≤ ∑ i, (1-(1-lam i)*p i) *
      J (c i) (s i) (lam i*p i/(1-(1-lam i)*p i)) := by
  let p := inactive m act
  have hl0 i := (hl i).le
  have hj a y : 0 ≤ joint m lam act a y := mul_nonneg (hm a) (kernel_nonneg hl0 hl' _ _)
  have hq y : 0 ≤ q m lam act y := Finset.sum_nonneg (fun a _ => hj a y)
  have hb i y := posterior_bounds m lam act hm hl0 hl' i y
  have ha i y : alpha m lam act i y ∈ Set.Icc 0 1 := by
    by_cases hh : q m lam act y = 0
    · simp [alpha,hh]
    · exact ⟨div_nonneg (hb i y).1 (hq y),
        (div_le_one (lt_of_le_of_ne (hq y) (Ne.symm hh))).2 (hb i y).2⟩
  have hp i : p i ≤ 1 := by
    unfold p inactive
    rw [←hm1]
    exact Finset.sum_le_sum (fun a _ => by split <;> simp [hm])
  have hz i : 0 < 1-(1-lam i)*p i := by
    have h := mul_le_mul_of_nonneg_left (hp i) (sub_nonneg.mpr (hl' i))
    linarith [hl i]
  have hmark (i : I) (y : I → Bool) : 0 ≤ mark i y := by unfold mark; split <;> norm_num
  have hw i y : q m lam act y * mark i y =
      ∑ a, if y i then joint m lam act a y else 0 := by
    unfold q mark
    cases y i <;> simp
  have hmass i : (∑ y, q m lam act y*mark i y) = 1-(1-lam i)*p i := by
    simp_rw [hw]
    rw [Finset.sum_comm]
    exact joint_inside m hm1 lam act i
  have hprod i y : (q m lam act y * mark i y) * alpha m lam act i y =
      num m lam act i y := by
    cases hy : y i with
    | false => simp [mark,num,hy]
    | true =>
      simp only [mark,hy,ite_true,mul_one,alpha]
      by_cases hz : q m lam act y = 0
      · have hn : num m lam act i y = 0 := by linarith [(hb i y).1,(hb i y).2]
        simp [hz,hn]
      · field_simp
  have hpost i : (∑ y, (q m lam act y*mark i y)*alpha m lam act i y) = lam i*p i := by
    simp_rw [hprod, num]
    rw [Finset.sum_comm]
    exact joint_inactive_inside m lam act i
  exact plane_sum_from_flagwise_bounds _ _ _ _ _ _ _ _ hq hmark ha hc hc' hz hmass hpost hupper

#print axioms kernel_nonneg
#print axioms posterior_bounds
#print axioms physical_flag_sum_bound
end PlatypusV2.PlanePosterior

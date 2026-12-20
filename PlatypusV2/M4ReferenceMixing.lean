module
public import PlatypusV2.M4QutritProfile
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

namespace PlatypusV2.M4ReferenceMixing
open Set Finset

noncomputable def mixingEntropy {J : Type*} [Fintype J] (m : J → ℝ) :=
  ∑ j, - (m j * Real.log (m j))

/-- The reference entropy pays the entire Jensen loss for an increasing
2-Lipschitz profile on [0,1], even if the profile is not convex. Using only
positive deviations avoids a binary-entropy lower bound. -/
theorem reference_entropy_pays_jensen {J : Type*} [Fintype J]
    (m u : J → ℝ) (hm : ∀ j, 0 < m j) (hM : ∑ j, m j = 1)
    (hu : ∀ j, u j ∈ Icc (0:ℝ) 1)
    (F : ℝ → ℝ) (hF : MonotoneOn F (Icc 0 1))
    (hLip : ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, x ≤ y → F y-F x ≤ 2*(y-x)) :
    F (∑ j,m j*u j) ≤ mixingEntropy m + ∑ j,m j*F (u j) := by
  classical
  let μ := ∑ j,m j*u j
  have hμ : μ ∈ Icc (0:ℝ) 1 := by
    refine ⟨sum_nonneg (fun j _ => mul_nonneg (hm j).le (hu j).1),?_⟩
    calc
      μ ≤ ∑ j, m j := sum_le_sum (fun j _ => mul_le_of_le_one_right (hm j).le (hu j).2)
      _ = 1 := hM
  have hd (j : J) : F μ-F (u j) ≤ 2*max 0 (μ-u j) := by
    rcases le_total (u j) μ with h | h
    · rw [max_eq_right (sub_nonneg.mpr h)]
      exact hLip (u j) (hu j) μ hμ h
    · rw [max_eq_left (sub_nonpos.mpr h),mul_zero]
      exact sub_nonpos.mpr (hF hμ (hu j) h)
  have hdev (j : J) : max 0 (μ-u j) ≤ ∑ k, m k * max 0 (u k-u j) := by
    apply max_le
    · exact sum_nonneg fun k _ => mul_nonneg (hm k).le (le_max_left _ _)
    · have hEq : μ-u j = ∑ k, m k*(u k-u j) := by
        simp only [μ,mul_sub,sum_sub_distrib,← sum_mul,hM,one_mul]
      rw [hEq]
      exact sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (le_max_right _ _) (hm k).le
  have hsym (a b : ℝ) : max 0 (a-b)+max 0 (b-a) = |a-b| := by
    rcases le_total a b with h | h
    · rw [max_eq_left (sub_nonpos.mpr h), max_eq_right (sub_nonneg.mpr h), abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    · rw [max_eq_right (sub_nonneg.mpr h), max_eq_left (sub_nonpos.mpr h), abs_of_nonneg (sub_nonneg.mpr h)]
      ring
  let P := ∑ j, ∑ k, m j * m k * max 0 (u k-u j)
  let D := ∑ j, ∑ k, m j * m k * |u k-u j|
  have hPD : 2*P = D := by
    have hswap : (∑ j, ∑ k, m j*m k*max 0 (u j-u k)) = P := by
      unfold P
      rw [sum_comm]
      apply sum_congr rfl
      intro j _
      apply sum_congr rfl
      intro k _
      rw [mul_comm (m k) (m j)]
    calc
      2*P = P + P := two_mul _
      _ = P + ∑ j, ∑ k, m j*m k*max 0 (u j-u k) := congrArg (P+·) hswap.symm
      _ = D := by simp only [P,D, ← sum_add_distrib, ← mul_add, hsym]
  have hD : D ≤ ∑ j, m j*(1-m j) := by
    unfold D
    apply sum_le_sum
    intro j _
    simp only [mul_assoc, ← mul_sum]
    apply mul_le_mul_of_nonneg_left _ (hm j).le
    have hsub : ∑ k, (if k=j then 0 else m k) = 1-m j := by
      have hh (k : J) : (if k=j then 0 else m k) = m k - (if k=j then m k else 0) := by
        split_ifs with h <;> simp
      simp [hh,sum_sub_distrib,hM]
    rw [← hsub]
    apply sum_le_sum
    intro k _
    by_cases he : k=j
    · simp [he]
    · rw [ite_eq_right he]
      apply mul_le_of_le_one_right (hm k).le
      exact abs_le.mpr ⟨by linarith [(hu k).1,(hu j).2],by linarith [(hu k).2,(hu j).1]⟩
  have hEnt : (∑ j, m j * (1-m j)) ≤ mixingEntropy m := by
    apply sum_le_sum
    intro j _
    nlinarith [mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (hm j)) (hm j).le]
  have htotal : (∑ j, m j*(F μ-F (u j))) ≤ 2*P := by
    dsimp only [P]
    rw [Finset.mul_sum]
    apply sum_le_sum
    intro j _
    have h := (hd j).trans (mul_le_mul_of_nonneg_left (hdev j) (show 0≤(2:ℝ) by norm_num))
    have h' := mul_le_mul_of_nonneg_left h (hm j).le
    refine h'.trans_eq ?_
    rw [mul_left_comm (m j) 2, Finset.mul_sum]
    simp only [mul_assoc]
  rw [hPD] at htotal
  have h := htotal.trans (hD.trans hEnt)
  simp only [mul_sub,sum_sub_distrib,← sum_mul,hM,one_mul] at h
  change F μ ≤ _
  linarith

#print axioms reference_entropy_pays_jensen
end PlatypusV2.M4ReferenceMixing

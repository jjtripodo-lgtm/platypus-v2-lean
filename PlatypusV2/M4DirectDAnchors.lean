module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace PlatypusV2.M4DirectAnchors

noncomputable def Dbox (r y q : ℝ) : ℝ :=
  3-r+1/y-3*q/(q-1)-3*(1-r)*q/(q+2)

private theorem firstAntitone {u v : ℝ} (hu : 1 < u) (huv : u ≤ v) :
    v/(v-1) ≤ u/(u-1) := by
  apply (div_le_div_iff₀ (by linarith) (by linarith)).2
  linarith

private theorem otherMonotone {u v : ℝ} (hu : 1 < u) (huv : u ≤ v) :
    u/(u+2) ≤ v/(v+2) := by
  apply (div_le_div_iff₀ (by linarith) (by linarith)).2
  nlinarith

theorem D_interval {r y q y₀ y₁ q₀ q₁ : ℝ} (hr : r ≤ 1) (hy : 0 < y₀)
    (h₀ : y₀ ≤ y) (h₁ : y ≤ y₁) (hq : 1 < q₀) (hq₀ : q₀ ≤ q) (hq₁ : q ≤ q₁) :
    3-r+1/y₁-3*q₀/(q₀-1)-3*(1-r)*q₁/(q₁+2) ≤ Dbox r y q ∧
      Dbox r y q ≤ 3-r+1/y₀-3*q₁/(q₁-1)-3*(1-r)*q₀/(q₀+2) := by
  have hy' := hy.trans_le h₀
  have hq' := hq.trans_le hq₀
  have hA := firstAntitone hq hq₀
  have hB := firstAntitone hq' hq₁
  have hC := otherMonotone hq hq₀
  have hD := otherMonotone hq' hq₁
  have hp : 0 ≤ 3*(1-r) := by linarith
  have hA' := mul_le_mul_of_nonneg_left hA (by norm_num : (0:ℝ) ≤ 3)
  have hB' := mul_le_mul_of_nonneg_left hB (by norm_num : (0:ℝ) ≤ 3)
  have hC' := mul_le_mul_of_nonneg_left hC hp
  have hD' := mul_le_mul_of_nonneg_left hD hp
  have hu := one_div_le_one_div_of_le hy h₀
  have hl := one_div_le_one_div_of_le hy' h₁
  simp only [← mul_div_assoc] at hA' hB' hC' hD'
  unfold Dbox
  constructor <;> linarith only [hA',hB',hC',hD',hu,hl]

private theorem exp_upper42 : Real.exp (6861/10000:ℝ) < 19860/10000 := by
  have h := (abs_sub_le_iff.mp (Real.exp_bound (x := (6861/10000:ℝ))
    (n := 8) (by norm_num) (by decide))).1
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  linarith

private theorem exp_lower42 : (19853/10000:ℝ) < Real.exp (3429/5000:ℝ) := by
  have h := (abs_sub_le_iff.mp (Real.exp_bound (x := (3429/5000:ℝ))
    (n := 8) (by norm_num) (by decide))).2
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  linarith

private theorem exp_upper43 : Real.exp (2757/4000:ℝ) < 199223/100000 := by
  have h := (abs_sub_le_iff.mp (Real.exp_bound (x := (2757/4000:ℝ))
    (n := 8) (by norm_num) (by decide))).1
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  linarith

private theorem exp_lower43 : (19918/10000:ℝ) < Real.exp (6891/10000:ℝ) := by
  have h := (abs_sub_le_iff.mp (Real.exp_bound (x := (6891/10000:ℝ))
    (n := 8) (by norm_num) (by decide))).2
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  linarith

private theorem square_exp_interval (y l u L U : ℝ) (hL : 0 ≤ L)
    (hLo : L ≤ Real.exp l) (hHi : Real.exp u ≤ U) (hl : l ≤ 3*y/2)
    (hu : 3*y/2 ≤ u) : L^2 ≤ Real.exp (3*y) ∧ Real.exp (3*y) ≤ U^2 := by
  have h₀ := hLo.trans (Real.exp_le_exp.mpr hl)
  have h₁ := (Real.exp_le_exp.mpr hu).trans hHi
  have hh : Real.exp (3*y) = Real.exp (3*y/2)*Real.exp (3*y/2) := by
    rw [← Real.exp_add]
    congr 1
    linarith
  rw [hh,pow_two,pow_two]
  exact ⟨mul_le_mul h₀ h₀ hL (Real.exp_pos _).le,
    mul_le_mul h₁ h₁ (Real.exp_pos _).le ((Real.exp_pos _).le.trans h₁)⟩

theorem D42 (y : ℝ) (h₀ : 4572/10000 ≤ y) (h₁ : y ≤ 4574/10000) :
    0 < Dbox (214/256) y (Real.exp (3*y)) := by
  obtain ⟨hL,hU⟩ := square_exp_interval y _ _ _ _ (by norm_num)
    exp_lower42.le exp_upper42.le (by linarith) (by linarith)
  have hq₀ : (3941/1000:ℝ) ≤ Real.exp (3*y) := by linarith
  have hq₁ : Real.exp (3*y) ≤ (3945/1000:ℝ) := by linarith
  have h := (D_interval (by norm_num : (214/256:ℝ) ≤ 1)
    (by norm_num) h₀ h₁ (by norm_num) hq₀ hq₁).1
  norm_num at h
  linarith

theorem D43 (y : ℝ) (h₀ : 4594/10000 ≤ y) (h₁ : y ≤ 4595/10000) :
    Dbox (213/256) y (Real.exp (3*y)) < 0 := by
  obtain ⟨hL,hU⟩ := square_exp_interval y _ _ _ _ (by norm_num)
    exp_lower43.le exp_upper43.le (by linarith) (by linarith)
  have hq₀ : (3967/1000:ℝ) ≤ Real.exp (3*y) := by linarith
  have hq₁ : Real.exp (3*y) ≤ (3969/1000:ℝ) := by linarith
  have h := (D_interval (by norm_num : (213/256:ℝ) ≤ 1)
    (by norm_num) h₀ h₁ (by norm_num) hq₀ hq₁).2
  norm_num at h
  linarith

theorem anchors (a : ℝ) (ha₀ : (38224508584003/10^14:ℝ) ≤ a)
    (ha₁ : a ≤ (38224508584005/10^14:ℝ)) :
    0 < Dbox (214/256) (a/(214/256)) (Real.exp (3*(a/(214/256)))) ∧
    Dbox (213/256) (a/(213/256)) (Real.exp (3*(a/(213/256)))) < 0 := by
  constructor
  · exact D42 _ (by linarith) (by linarith)
  · exact D43 _ (by linarith) (by linarith)

#print axioms anchors
end PlatypusV2.M4DirectAnchors

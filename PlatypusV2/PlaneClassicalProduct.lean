module
public import PlatypusV2.PlaneEntropyChain
public import Mathlib.Data.Fintype.Pi

@[expose] public section

open BigOperators
namespace PlatypusV2.PlaneClassicalProduct
open PlaneEntropyChain
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {X : I → Type*} [∀ i, Fintype (X i)]

noncomputable def compound (p : ∀ i, X i → ℝ) (x : ∀ i, X i) := ∏ i, p i (x i)

theorem compound_normalized (p : ∀ i, X i → ℝ) (hp : ∀ i, (∑ a, p i a)=1) :
    (∑ x, compound p x) = 1 := by
  unfold compound
  rw [← Fintype.prod_sum p]
  simp [hp]

theorem product_sum_weighted (p : ∀ i, X i → ℝ)
    (hp : ∀ i, (∑ a, p i a)=1) (i : I) (f : ℝ → ℝ) :
    (∑ x, compound p x * f (p i (x i))) = ∑ a, p i a*f (p i a) := by
  classical
  let g (j : I) (a : X j) := if j=i then p j a*f (p j a) else p j a
  have hprod (x : ∀ i, X i) : compound p x * f (p i (x i)) = ∏ j, g j (x j) := by
    unfold compound
    rw [← Finset.mul_prod_erase Finset.univ (fun j => p j (x j)) (Finset.mem_univ i)]
    rw [← Finset.mul_prod_erase Finset.univ (fun j => g j (x j)) (Finset.mem_univ i)]
    have he : (∏ j ∈ Finset.univ.erase i, g j (x j)) = ∏ j ∈ Finset.univ.erase i, p j (x j) := by
      apply Finset.prod_congr rfl
      intro j hj
      simp [g,(Finset.mem_erase.mp hj).1]
    rw [he]
    simp [g]
    ring
  simp_rw [hprod]
  rw [← Fintype.prod_sum g]
  rw [Finset.prod_eq_single i]
  · simp [g]
  · intro j _ hj
    simpa [g,hj] using hp j
  · simp

theorem shannon_compound (p : ∀ i, X i → ℝ) (hp : ∀ i, (∑ a, p i a)=1) :
    shannon (compound p) = ∑ i, shannon (p i) := by
  classical
  unfold shannon
  have hlog (x : ∀ i, X i) :
      Real.negMulLog (compound p x) = ∑ i, compound p x * (-Real.log (p i (x i))) := by
    by_cases hx : ∀ i, p i (x i) ≠ 0
    · simp only [Real.negMulLog_def,← Finset.mul_sum,Finset.sum_neg_distrib]
      have hh : Real.log (compound p x) = ∑ i, Real.log (p i (x i)) :=
        Real.log_prod (fun i _ => hx i)
      rw [hh]
      ring
    · push Not at hx
      obtain ⟨i,hi⟩ := hx
      have hz : compound p x=0 := Finset.prod_eq_zero (Finset.mem_univ i) hi
      simp [hz]
  simp_rw [hlog]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [product_sum_weighted p hp i (fun x => -Real.log x)]
  simp only [Real.negMulLog_def,mul_neg,neg_mul]

#print axioms shannon_compound
end PlatypusV2.PlaneClassicalProduct

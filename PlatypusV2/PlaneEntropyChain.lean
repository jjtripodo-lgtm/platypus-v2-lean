module
public import PlatypusV2.PlaneConcavity
public import Mathlib.Tactic.Positivity

@[expose] public section

open BigOperators
namespace PlatypusV2.PlaneEntropyChain

noncomputable def shannon {X : Type*} [Fintype X] (q : X → ℝ) : ℝ :=
  ∑ x, Real.negMulLog (q x)

/-- Exact probability-chain rule, valid also when a marginal outcome has zero mass. -/
theorem shannon_chain {A Y : Type*} [Fintype A] [Fintype Y]
    (joint : A → Y → ℝ) (hj : ∀ a y, 0 ≤ joint a y) :
    let p := fun a => ∑ y, joint a y
    (∑ a, shannon (joint a)) =
      shannon p + ∑ a, p a * shannon (fun y => joint a y / p a) := by
  let p := fun a => ∑ y, joint a y
  change _ = shannon p + ∑ a, p a * shannon (fun y => joint a y / p a)
  unfold shannon
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : p a = 0
  · have hz y : joint a y = 0 := by
      have hle := Finset.single_le_sum (f := joint a) (fun i _ => hj a i) (Finset.mem_univ y)
      change joint a y ≤ p a at hle
      exact le_antisymm (hle.trans_eq h) (hj a y)
    simp [h,hz]
  · let cond := fun y => joint a y / p a
    have hs : ∑ y, cond y = 1 := by
      simp only [cond, ← Finset.sum_div]
      exact div_self h
    have hr y : joint a y = p a * cond y := by
      change _ = p a * (joint a y / p a)
      field_simp
    simp_rw [hr, Real.negMulLog_mul]
    rw [Finset.sum_add_distrib, ←Finset.sum_mul, ←Finset.mul_sum, hs, one_mul]
    simp [h]

/-- The receiver and environment flag costs exchange by Shannon's chain
rule, without an extra flag made available to the receiver. -/
theorem swap_flag_costs {A Y : Type*} [Fintype A] [Fintype Y]
    (joint : A → Y → ℝ) (hj : ∀ a y, 0 ≤ joint a y) :
    let p := fun a => ∑ y, joint a y
    let q := fun y => ∑ a, joint a y
    shannon p + (∑ a, p a * shannon (fun y => joint a y/p a)) - shannon q =
      ∑ y, q y * shannon (fun a => joint a y/q y) := by
  dsimp only
  rw [← shannon_chain joint hj]
  have hs := shannon_chain (fun y a => joint a y) (fun y a => hj a y)
  dsimp only at hs
  have he : (∑ a, shannon (joint a)) = ∑ y, shannon (fun a => joint a y) := by
    unfold shannon
    exact Finset.sum_comm
  rw [he, hs]
  ring

theorem binary_grouping (p l : ℝ) (hz : 0 < 1-(1-l)*p) :
    let z := 1-(1-l)*p
    let a := l*p/z
    Real.binEntropy p + p*Real.binEntropy l =
      Real.binEntropy z + z*Real.binEntropy a := by
  let z := 1-(1-l)*p
  let a := l*p/z
  have h1 : z*a = p*l := by dsimp [a]; field_simp [show z ≠ 0 from hz.ne']
  have h2 : z*(1-a) = 1-p := by
    have he := h1
    dsimp [z] at he ⊢
    linarith only [he, show (1-(1-l)*p)*(1-a) + (1-(1-l)*p)*a = 1-(1-l)*p by ring,
      show 1-(1-l)*p-p*l = 1-p by ring]
  have h3 : 1-z = p*(1-l) := by dsimp [z]; ring
  have mulentropy (x y : ℝ) : x*Real.negMulLog y =
      Real.negMulLog (x*y)-y*Real.negMulLog x := by rw [Real.negMulLog_mul]; ring
  change Real.binEntropy p + p*Real.binEntropy l =
      Real.binEntropy z + z*Real.binEntropy a
  simp only [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  rw [mul_add p, mulentropy p l, mulentropy p (1-l), mul_add z,
    mulentropy z a, mulentropy z (1-a), h1,h2,h3]
  ring

#print axioms shannon_chain
#print axioms swap_flag_costs
#print axioms binary_grouping
end PlatypusV2.PlaneEntropyChain

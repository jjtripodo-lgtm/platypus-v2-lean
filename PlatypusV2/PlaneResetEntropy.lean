module
public import PlatypusV2.PlaneReceiverEntropy

@[expose] public section

open BigOperators Matrix
open scoped ComplexOrder
namespace PlatypusV2.PlaneResetEntropy
open PlanePhysicalFlags PlaneFlagIdentification PlaneFlagMass PlaneFlagIndex
open PlaneReceiverEntropy PlanePhysicalPosterior PlaneFlagMatrices
open TriangleMatrixEntropy M4SpectralEntropy PlaneEntropyChain PlaneClassicalProduct
open HeterogeneousPlatypus
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {P Q : I → Type*} [∀ i, Fintype (P i)] [∀ i, Fintype (Q i)]
variable [∀ i, DecidableEq (P i)] [∀ i, DecidableEq (Q i)]

def outProb (t : ∀ i, Env (P i) (Q i) → ℂ) (i : I) (a : Q i) : ℝ :=
  (t i (Sum.inr a)).re

theorem shannon_scaled {X : Type*} [Fintype X] (u : X → ℝ) (p : ℝ)
    (hn : (∑ x, u x)=1 ∨ p=0) :
    shannon (fun x => p*u x) = Real.negMulLog p + p*shannon u := by
  rcases hn with hn | rfl
  · unfold shannon
    simp_rw [Real.negMulLog_mul,Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum,hn,one_mul]
  · simp [shannon]

theorem real_reset_split (q : ∀ i, P i ≃ Bool) (r t : ∀ i, Env (P i) (Q i) → ℂ)
    (lam β : I → ℝ)
    (hr : ∀ i e, r i e * (starRingEnd ℂ) (r i e) =
      ((localWeight (lam i) false (!outside e) : ℝ) : ℂ)*t i e)
    (ht : ∀ i (a : P i), t i (Sum.inl a) = spinProb β i (q i a))
    (i : I) :
    (∀ a : P i, resetProb r i (Sum.inl a) =
      lam i*(if q i a then 1-β i else β i)) ∧
    (∀ a : Q i, resetProb r i (Sum.inr a) = (1-lam i)*outProb t i a) := by
  constructor
  · intro a
    have hh := congrArg Complex.re (hr i (Sum.inl a))
    simpa [Complex.mul_conj, Complex.re_ofReal_mul, resetProb, outside, localWeight,ht,spinProb] using hh
  · intro a
    have hh := congrArg Complex.re (hr i (Sum.inr a))
    simpa [Complex.mul_conj, Complex.re_ofReal_mul, resetProb, outside, localWeight,outProb] using hh

theorem reset_entropy_split (q : ∀ i, P i ≃ Bool) (r t : ∀ i, Env (P i) (Q i) → ℂ)
    (lam β : I → ℝ) (hl' : ∀ i, lam i ≤ 1)
    (hr : ∀ i e, r i e * (starRingEnd ℂ) (r i e) =
      ((localWeight (lam i) false (!outside e) : ℝ) : ℂ)*t i e)
    (ht : ∀ i (a : P i), t i (Sum.inl a) = spinProb β i (q i a))
    (ho : ∀ i, 0 < 1-lam i → (∑ a : Q i, outProb t i a)=1)
    (i : I) :
    shannon (resetProb r i) = Real.binEntropy (lam i) +
      lam i*Real.binEntropy (β i) + (1-lam i)*shannon (outProb t i) := by
  obtain ⟨hi,hh⟩ := real_reset_split q r t lam β hr ht i
  unfold shannon
  rw [Fintype.sum_sum_type]
  simp_rw [hi,hh]
  change shannon (fun a : P i => lam i * (if q i a then 1-β i else β i)) +
      shannon (fun a : Q i => (1-lam i)*outProb t i a) = _
  have hn : (∑ a : P i, (if q i a then 1-β i else β i)) = 1 := by
    rw [Equiv.sum_comp (q i) (fun b : Bool => if b then 1-β i else β i)]
    simp
  have ho' : (∑ a : Q i, outProb t i a) = 1 ∨ 1-lam i=0 := by
    rcases (sub_nonneg.mpr (hl' i)).eq_or_lt with h | h
    · exact Or.inr h.symm
    · exact Or.inl (ho i h)
  rw [shannon_scaled _ _ (Or.inl hn),shannon_scaled _ _ ho']
  have hq : shannon (fun a : P i => if q i a then 1-β i else β i) = Real.binEntropy (β i) := by
    unfold shannon
    rw [Equiv.sum_comp (q i) (fun b : Bool => Real.negMulLog (if b then 1-β i else β i))]
    simp [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub,add_comm]
  rw [hq,Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub (lam i)]
  simp only [shannon]
  ring

theorem flag_positive_implies_outside_mass {ρ : Matrix (Inputs P) (Inputs P) ℂ}
    {lam : I → ℝ} (hl' : ∀ i, lam i ≤ 1) {y : I → Bool}
    (hy : 0 < flagMass ρ lam y) (i : OutsideSite y) : 0 < 1-lam i.1 := by
  rcases (sub_nonneg.mpr (hl' i.1)).eq_or_lt with h | h
  · have hw (z : I → Bool) : kernel lam z y = 0 := by
      unfold kernel
      apply Finset.prod_eq_zero (f := fun j => localWeight (lam j) (z j) (y j)) (Finset.mem_univ i.1)
      cases hz : z i.1 <;> simp [localWeight,i.2,←h]
    have hz : flagMass ρ lam y = 0 := by simp [flagMass,jointMass,hw]
    linarith
  · exact h

theorem outside_entropy_sum (t : ∀ i, Env (P i) (Q i) → ℂ) (y : I → Bool)
    (hn : ∀ (i : OutsideSite y) (a : Q i.1), 0 ≤ t i.1 (Sum.inr a))
    (ht : ∀ i : OutsideSite y, (∑ a, outProb t i.1 a)=1) :
    entropy _ (outsideDensity_psd t y hn) = ∑ i : OutsideSite y, shannon (outProb t i.1) := by
  have he (i : OutsideSite y) (a : Q i.1) : (outProb t i.1 a : ℂ)=t i.1 (Sum.inr a) :=
    Complex.ext rfl (Complex.nonneg_iff.mp (hn i a)).2
  have hb : outsideDensity t y = diagonal (fun v : OutBasis Q y =>
      ((compound (fun i : OutsideSite y => outProb t i.1) v : ℝ) : ℂ)) := by
    unfold outsideDensity
    simp [compound,Complex.ofReal_prod,he]
  have hD : (diagonal (fun v : OutBasis Q y =>
      ((compound (fun i : OutsideSite y => outProb t i.1) v : ℝ) : ℂ))).PosSemidef := by
    rw [←hb]
    exact outsideDensity_psd t y hn
  have hE : entropy _ (outsideDensity_psd t y hn) = entropy _ hD := by
    let A := outsideDensity t y
    let B := diagonal (fun v : OutBasis Q y =>
      ((compound (fun i : OutsideSite y => outProb t i.1) v : ℝ) : ℂ))
    have aux (M N : Matrix (OutBasis Q y) (OutBasis Q y) ℂ)
        (hM : M.PosSemidef) (hN : N.PosSemidef) (h : M=N) : entropy M hM=entropy N hN := by
      subst N
      rfl
    exact aux A B (outsideDensity_psd t y hn) hD hb
  rw [hE,entropy_diagonal]
  exact shannon_compound _ ht

#print axioms reset_entropy_split
#print axioms outside_entropy_sum
end PlatypusV2.PlaneResetEntropy

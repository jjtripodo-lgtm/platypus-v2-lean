module
public import PlatypusV2.PlaneResetEntropy

@[expose] public section

open BigOperators Matrix
open scoped ComplexOrder
namespace PlatypusV2.PlaneProductAttainment
open PlanePhysicalFlags PlanePhysicalReceiver PlanePhysicalPinch PlaneReceiverEntropy
open PlaneClassicalProduct PlaneEntropyChain M4SpectralEntropy TriangleMatrixEntropy
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {P Q : I → Type*} [∀ i, Fintype (P i)] [∀ i, Fintype (Q i)]
variable [∀ i, DecidableEq (P i)] [∀ i, DecidableEq (Q i)]

def inLaw (p : I → ℝ) (w : ∀ i, P i) (i : I) : In (P i) → ℝ
  | Sum.inl _ => p i
  | Sum.inr u => if u=w i then 1-p i else 0

def recvLaw (r : ∀ i, Env (P i) (Q i) → ℂ) (p : I → ℝ) (i : I) : Recv (P i) (Q i) → ℝ
  | Sum.inl e => p i * resetProb r i e
  | Sum.inr _ => 1-p i

def envLaw (r : ∀ i, Env (P i) (Q i) → ℂ) (p : I → ℝ) (w : ∀ i, P i) (i : I)
    (e : Env (P i) (Q i)) : ℝ :=
  p i * resetProb r i e + (if e=Sum.inl (w i) then 1-p i else 0)

noncomputable def alignedProduct (p : I → ℝ) (w : ∀ i, P i) :
    Matrix (Inputs P) (Inputs P) ℂ := diagonal (fun a => (compound (inLaw p w) a : ℂ))

theorem inLaw_sum (p : I → ℝ) (w : ∀ i, P i) (i : I) :
    (∑ a, inLaw p w i a) = 1 := by simp [inLaw,Fintype.sum_sum_type]

theorem alignedProduct_psd (p : I → ℝ) (w : ∀ i, P i) (hp : ∀ i, p i ∈ Set.Icc 0 1) :
    (alignedProduct p w).PosSemidef := by
  apply Matrix.PosSemidef.diagonal
  intro a
  exact Complex.nonneg_iff.mpr ⟨Finset.prod_nonneg (fun i _ => by
    cases a i with
    | inl _ => exact (hp i).1
    | inr _ => simp only [inLaw]; split <;> linarith [(hp i).2]),rfl⟩

theorem alignedProduct_trace (p : I → ℝ) (w : ∀ i, P i) :
    (alignedProduct p w).trace = 1 := by
  unfold alignedProduct Matrix.trace Matrix.diag
  rw [show (∑ i, diagonal (fun a => ↑(compound (inLaw p w) a)) i i) =
      ((∑ a, compound (inLaw p w) a : ℝ) : ℂ) by simp]
  rw [compound_normalized _ (inLaw_sum p w),Complex.ofReal_one]

theorem alignedProduct_pinched (p : I → ℝ) (w : ∀ i, P i) :
    activityPinch (alignedProduct p w) = alignedProduct p w := by
  ext a b
  by_cases h : a=b
  · subst b
    simp [activityPinch]
  · simp [activityPinch, alignedProduct,h]

theorem envLocal_product (r : ∀ i, Env (P i) (Q i) → ℂ) (p : I → ℝ)
    (w : ∀ i, P i) (i : I) (e f : Env (P i) (Q i)) :
    (∑ a : In (P i), localEnv (r i) e f a a * (inLaw p w i a : ℂ)) =
      if e=f then (envLaw r p w i e : ℂ) else 0 := by
  classical
  rw [Fintype.sum_sum_type]
  by_cases h : e=f
  · subst f
    simp only [env_idle_idle,ite_true,env_active_active,and_self,inLaw,Fintype.sum_unique]
    by_cases h' : e=Sum.inl (w i)
    · rw [h']
      simp [envLaw,resetProb,Complex.mul_conj,ite_mul, mul_comm,apply_ite Complex.ofReal]
    · simp [envLaw,resetProb,Complex.mul_conj, mul_comm,apply_ite Complex.ofReal,h']
      apply Finset.sum_eq_zero
      intro a _
      by_cases ha : a=w i
      · subst a; simp [h']
      · simp [ha]
  · have hh (a : P i) : ¬(e=Sum.inl a ∧ f=Sum.inl a) :=
      fun h' => h (h'.1.trans h'.2.symm)
    simp [env_idle_idle,env_active_active,h,hh]

theorem recvLocal_product (r : ∀ i, Env (P i) (Q i) → ℂ) (p : I → ℝ)
    (w : ∀ i, P i) (i : I) (b : Recv (P i) (Q i)) :
    (∑ a : In (P i), recvWeight (r i) b a * (inLaw p w i a : ℂ)) =
      (recvLaw r p i b : ℂ) := by
  cases b <;> simp [Fintype.sum_sum_type,recvWeight,inLaw,recvLaw,resetProb,
    Complex.mul_conj,mul_comm,apply_ite Complex.ofReal]

theorem product_environment (r : ∀ i, Env (P i) (Q i) → ℂ) (p : I → ℝ) (w : ∀ i, P i) :
    tensorEnv r (alignedProduct p w) =
      diagonal (fun e => (compound (envLaw r p w) e : ℂ)) := by
  classical
  apply Matrix.ext
  intro e f
  rw [tensorEnv_factorization]
  simp only [alignedProduct,Matrix.diagonal_apply,mul_ite,mul_zero]
  simp
  simp only [compound,Complex.ofReal_prod,← Finset.prod_mul_distrib]
  rw [←Fintype.prod_sum (fun i (a : In (P i)) =>
    localEnv (r i) (e i) (f i) a a * (inLaw p w i a : ℂ))]
  simp_rw [envLocal_product]
  by_cases h : e=f
  · subst f
    simp
  · have hh : ∃ i, e i ≠ f i := by
      by_contra! hc
      exact h (funext hc)
    obtain ⟨i,hi⟩ := hh
    have hz := Finset.prod_eq_zero (f := fun i =>
      if e i=f i then (envLaw r p w i (e i) : ℂ) else 0) (Finset.mem_univ i) (by simp [hi])
    simp [h,hz]

theorem product_receiver (r : ∀ i, Env (P i) (Q i) → ℂ) (p : I → ℝ) (w : ∀ i, P i) :
    tensorRecv r (alignedProduct p w) =
      diagonal (fun b => (compound (recvLaw r p) b : ℂ)) := by
  classical
  apply Matrix.ext
  intro b c
  rw [←alignedProduct_pinched p w,tensorRecv_pinch_exact,alignedProduct]
  by_cases h : b=c
  · subst c
    simp only [ite_true,Matrix.diagonal_apply_eq,compound,Complex.ofReal_prod,← Finset.prod_mul_distrib]
    rw [←Fintype.prod_sum (fun i (a : In (P i)) =>
      recvWeight (r i) (b i) a * (inLaw p w i a : ℂ))]
    simp only [recvLocal_product]
  · simp [h]

private theorem entropy_congr {U : Type*} [Fintype U] [DecidableEq U] (A B : Matrix U U ℂ)
    (ha : A.PosSemidef) (hb : B.PosSemidef) (h : A=B) : entropy A ha=entropy B hb := by
  subst B
  rfl

theorem product_coherent_score (r : ∀ i, Env (P i) (Q i) → ℂ) (p : I → ℝ) (w : ∀ i, P i)
    (hp : ∀ i, p i ∈ Set.Icc 0 1) (hr : ∀ i, (∑ e, resetProb r i e)=1) :
    coherent r (alignedProduct p w) (alignedProduct_psd p w hp) =
      ∑ i, (shannon (recvLaw r p i) - shannon (envLaw r p w i)) := by
  have hRs i : (∑ b, recvLaw r p i b)=1 := by
    simp only [recvLaw, Fintype.sum_sum_type,Fintype.sum_unique,←Finset.mul_sum,hr,mul_one]
    ring
  have hEs i : (∑ e, envLaw r p w i e)=1 := by
    unfold envLaw
    rw [Finset.sum_add_distrib,← Finset.mul_sum,hr]
    simp
  have hρ := alignedProduct_psd p w hp
  have hrp := product_receiver r p w
  have hep := product_environment r p w
  have hR : (diagonal (fun b => (compound (recvLaw r p) b : ℂ))).PosSemidef := by
    rw [←hrp]; exact tensorRecv_psd r hρ
  have hE : (diagonal (fun e => (compound (envLaw r p w) e : ℂ))).PosSemidef := by
    rw [←hep]; exact tensorEnv_psd r hρ
  have hRc : entropy _ (tensorRecv_psd r hρ) = entropy _ hR :=
    entropy_congr _ _ _ _ hrp
  have hEc : entropy _ (tensorEnv_psd r hρ) = entropy _ hE :=
    entropy_congr _ _ _ _ hep
  unfold coherent
  rw [hRc,hEc,entropy_diagonal,entropy_diagonal]
  change shannon (compound (recvLaw r p)) - shannon (compound (envLaw r p w)) = _
  rw [shannon_compound _ hRs,shannon_compound _ hEs,Finset.sum_sub_distrib]

#print axioms product_coherent_score
end PlatypusV2.PlaneProductAttainment

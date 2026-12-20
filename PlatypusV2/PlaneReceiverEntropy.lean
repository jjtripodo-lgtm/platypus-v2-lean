module
public import PlatypusV2.PlanePhysicalEntropy
public import PlatypusV2.PlaneClassicalProduct

@[expose] public section

open BigOperators Matrix
open scoped ComplexOrder
namespace PlatypusV2.PlaneReceiverEntropy
open PlanePhysicalFlags PlanePhysicalReceiver PlaneSectorDensity PlaneFlagIndex
open PlanePhysicalPinch PlaneDependentEntropy PlaneEntropyChain PlaneClassicalProduct
open TriangleMatrixEntropy M4SpectralEntropy
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {P Q : I → Type*} [∀ i, Fintype (P i)] [∀ i, Fintype (Q i)]
variable [∀ i, DecidableEq (P i)] [∀ i, DecidableEq (Q i)]

abbrev IdleWord (P Q : I → Type*) (z : I → Bool) :=
  (i : OutsideSite z) → Env (P i.1) (Q i.1)

def isStar {A B : Type*} : Recv A B → Bool
  | Sum.inl _ => false
  | Sum.inr _ => true

def recvActivity (b : Recvs P Q) : I → Bool := fun i => isStar (b i)

def receiverJoin (z : I → Bool) (w : IdleWord P Q z) : Recvs P Q := fun i =>
  if h : z i=false then Sum.inl (w ⟨i,h⟩) else Sum.inr ()

theorem receiverJoin_activity (z : I → Bool) (w : IdleWord P Q z) :
    recvActivity (receiverJoin z w) = z := by
  funext i
  cases h : z i <;> simp [recvActivity,receiverJoin,isStar,h]

def idleOutcome {A B : Type*} (b : Recv A B) (h : isStar b=false) : Env A B :=
  match b with
  | Sum.inl e => e
  | Sum.inr _ => False.elim (by simp [isStar] at h)

theorem idleOutcome_inl {A B : Type*} (b : Recv A B) (h : isStar b=false) :
    Sum.inl (idleOutcome b h)=b := by
  cases b with
  | inl e => rfl
  | inr u => simp [isStar] at h

def receiverFiberEquiv (z : I → Bool) : IdleWord P Q z ≃ {b : Recvs P Q // recvActivity b=z} where
  toFun w := ⟨receiverJoin z w, receiverJoin_activity z w⟩
  invFun b i := idleOutcome (b.1 i.1) ((congrFun b.2 i.1).trans i.2)
  left_inv w := by
    funext i
    apply Sum.inl.inj
    exact (idleOutcome_inl _ _).trans (by simp [receiverJoin,i.2])
  right_inv b := by
    apply Subtype.ext
    funext i
    change receiverJoin z (fun j => idleOutcome (b.1 j.1) ((congrFun b.2 j.1).trans j.2)) i = b.1 i
    have hh := congrFun b.2 i
    change isStar (b.1 i)=z i at hh
    cases h : b.1 i with
    | inl e =>
      have hi : z i=false := hh.symm.trans (by rw [h]; rfl)
      simp only [receiverJoin,hi,dite_true]
      exact (idleOutcome_inl _ _).trans h
    | inr u =>
      cases u
      have hi : z i=true := hh.symm.trans (by rw [h]; rfl)
      simp [receiverJoin,hi]

def receiverEquiv : (Σ z : I → Bool, IdleWord P Q z) ≃ Recvs P Q :=
  (Equiv.sigmaCongrRight receiverFiberEquiv).trans (Equiv.sigmaFiberEquiv recvActivity)

def resetProb (r : ∀ i, Env (P i) (Q i) → ℂ) (i : I) (e : Env (P i) (Q i)) : ℝ :=
  Complex.normSq (r i e)

theorem recv_product_diag (r : ∀ i, Env (P i) (Q i) → ℂ) (z : I → Bool)
    (w : IdleWord P Q z) (a : Inputs P) :
    (∏ i, recvWeight (r i) (receiverJoin z w i) (a i)) =
      if activity a=z then ((compound (fun i : OutsideSite z => resetProb r i.1) w : ℝ) : ℂ) else 0 := by
  classical
  by_cases h : activity a=z
  · simp only [h,ite_true]
    let g i := recvWeight (r i) (receiverJoin z w i) (a i)
    change (∏ i, g i) = _
    rw [← Finset.prod_filter_of_ne (p := fun i => z i=false)]
    · rw [Finset.prod_subtype (p := fun i => z i=false) _ (fun i => Finset.mem_filter_univ i)]
      simp only [compound,Complex.ofReal_prod]
      apply Finset.prod_congr rfl
      intro i _
      have hh := congrFun h i.1
      cases ha : a i.1 with
      | inl u => simp [g,recvWeight,receiverJoin,i.2,ha,resetProb,Complex.mul_conj]
      | inr v => simp [activity,active,ha,i.2] at hh
    · intro i _ hn
      have hh := congrFun h i
      cases hz : z i
      · rfl
      · exfalso
        cases ha : a i with
        | inl u => simp [activity,active,ha,hz] at hh
        | inr v => exact hn (by simp [g,recvWeight,receiverJoin,hz,ha])
  · have hh : ∃ i, active (a i) ≠ z i := by
      by_contra! hc
      exact h (funext hc)
    obtain ⟨i,hi⟩ := hh
    simp only [h,ite_false]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    cases hz : z i <;> cases ha : a i <;> simp_all [receiverJoin,recvWeight,active]

theorem receiver_physical_diagonal_law (r : ∀ i, Env (P i) (Q i) → ℂ)
    (ρ : Matrix (Inputs P) (Inputs P) ℂ) (hρ : ρ.PosSemidef) (z : I → Bool) (w : IdleWord P Q z) :
    tensorRecv r (activityPinch ρ) (receiverJoin z w) (receiverJoin z w) =
      ((sectorMass z ρ * compound (fun i : OutsideSite z => resetProb r i.1) w : ℝ) : ℂ) := by
  rw [tensorRecv_pinch_exact]
  simp only [ite_true]
  simp_rw [recv_product_diag,ite_mul,zero_mul,Complex.ofReal_mul,sectorMass_cast z hρ,restricted_trace]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : activity a=z <;> simp [h,mul_comm]

theorem receiver_entropy_formula (r : ∀ i, Env (P i) (Q i) → ℂ)
    (hr : ∀ i, (∑ e : Env (P i) (Q i), resetProb r i e) = 1)
    (ρ : Matrix (Inputs P) (Inputs P) ℂ) (hρ : ρ.PosSemidef) :
    entropy _ (tensorRecv_psd r (activityPinch_psd hρ)) =
      shannon (fun z => sectorMass z ρ) +
        ∑ z : I → Bool, sectorMass z ρ * ∑ i : OutsideSite z, shannon (resetProb r i.1) := by
  let D (i : Σ z : I → Bool, IdleWord P Q z) : ℝ :=
    sectorMass i.1 ρ * compound (fun j : OutsideSite i.1 => resetProb r j.1) i.2
  let M : Matrix (Recvs P Q) (Recvs P Q) ℂ := tensorRecv r (activityPinch ρ)
  let E : (Σ z : I → Bool, IdleWord P Q z) ≃ Recvs P Q := receiverEquiv
  have hM : M.PosSemidef := tensorRecv_psd r (activityPinch_psd hρ)
  have hEq : M.submatrix E E = diagonal (fun i => (D i : ℂ)) := by
    apply Matrix.ext
    rintro ⟨y,u⟩ ⟨z,v⟩
    by_cases hh : (⟨y,u⟩ : Σ z : I → Bool, IdleWord P Q z)=⟨z,v⟩
    · have heq : y=z := congrArg Sigma.fst hh
      subst z
      have hv : u=v := by simpa using hh
      subst v
      rw [Matrix.diagonal_apply_eq]
      exact receiver_physical_diagonal_law r ρ hρ y u
    · have hn : receiverJoin y u ≠ receiverJoin z v := fun h => hh (E.injective h)
      change tensorRecv r (activityPinch ρ) (receiverJoin y u) (receiverJoin z v) =
        diagonal (fun i => (D i : ℂ)) ⟨y,u⟩ ⟨z,v⟩
      simp [tensorRecv_pinch_exact,hn,hh]
  have hD : (diagonal (fun i => (D i : ℂ))).PosSemidef := by
    rw [←hEq]
    exact hM.submatrix E
  have hmatch : entropy _ (hM.submatrix E) = entropy _ hD := by
    have he (A B : Matrix (Σ z : I → Bool, IdleWord P Q z) _ ℂ)
        (ha : A.PosSemidef) (hb : B.PosSemidef) (h : A=B) : entropy A ha=entropy B hb := by
      subst B; rfl
    exact he _ _ _ _ hEq
  have hEnt := (entropy_reindex_equiv E hM (hM.submatrix E)).symm.trans
    (hmatch.trans (entropy_diagonal D hD))
  rw [hEnt,Fintype.sum_sigma]
  unfold D
  have hn (z : I → Bool) : (∑ w : IdleWord P Q z, compound (fun i : OutsideSite z => resetProb r i.1) w) = 1 :=
    compound_normalized _ (fun i => hr i.1)
  simp_rw [Real.negMulLog_mul,Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum,hn,one_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro z _
  congr 1
  exact shannon_compound _ (fun i => hr i.1)

#print axioms receiver_entropy_formula
end PlatypusV2.PlaneReceiverEntropy

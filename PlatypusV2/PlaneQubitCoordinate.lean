module
public import PlatypusV2.PlaneLiftEntry
public import PlatypusV2.PlaneClosedQubitMixture

@[expose] public section

open BigOperators Matrix
set_option linter.unusedSectionVars false
open scoped ComplexOrder
namespace PlatypusV2.PlaneQubitCoordinate
open PlanePhysicalFlags PlaneFlagIdentification PlaneSectorDensity PlaneSectorRecovery PlaneLiftEntry
open HeterogeneousPlatypus PlatypusSectorAverage

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {P Q : I → Type*}
variable [∀ i, Fintype (P i)] [∀ i, DecidableEq (P i)] [∀ i, DecidableEq (Q i)]

def liftActivity (y : I → Bool) (S : Finset (ActiveSite y)) (i : I) : Bool :=
  if h : y i = true then decide (⟨i,h⟩ ∈ S) else false

theorem liftActivity_feasible (y : I → Bool) (S : Finset (ActiveSite y)) {i : I}
    (hi : liftActivity y S i = true) : y i = true := by
  unfold liftActivity at hi
  split at hi
  · assumption
  · simp at hi

theorem active_mem_lift (y : I → Bool) (S : Finset (ActiveSite y)) (i : ActiveSite y) :
    liftActivity y S i.1 = true ↔ i ∈ S := by simp [liftActivity, i.2]

def siteEquiv (y : I → Bool) (S : Finset (ActiveSite y)) :
    ActiveSite (liftActivity y S) ≃ {i : ActiveSite y // i ∈ S} where
  toFun i :=
    ⟨⟨i.1,liftActivity_feasible y S i.2⟩,
      (active_mem_lift y S ⟨i.1,liftActivity_feasible y S i.2⟩).mp i.2⟩
  invFun i := ⟨i.1.1,(active_mem_lift y S i.1).mpr i.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

def basisEquiv (q : ∀ i, P i ≃ Bool) (y : I → Bool) (S : Finset (ActiveSite y)) :
    SectorIndex P (liftActivity y S) ≃ Spin S where
  toFun v i := q i.1.1 (v ((siteEquiv y S).symm i))
  invFun v i := (q i.1).symm (v (siteEquiv y S i))
  left_inv v := by
    funext i
    change (q i.1).symm ((q i.1) (v i)) = v i
    exact (q i.1).symm_apply_apply (v i)
  right_inv v := by
    funext i
    change q i.1.1 ((q i.1.1).symm (v i)) = v i
    exact (q i.1.1).apply_symm_apply (v i)

theorem outsideFalse {e : Envs P Q} {y : I → Bool} (h : insideFlag e = y)
    (i : ActiveSite y) : outside (e i.1) = false := by
  have hh := (congrFun h i.1).trans i.2
  simpa [insideFlag] using hh

def physSpin (q : ∀ i, P i ≃ Bool) (y : I → Bool) (e : Envs P Q)
    (h : insideFlag e = y) : Spin (Finset.univ : Finset (ActiveSite y)) :=
  fun i => q i.1.1 (insideCoord (e i.1.1) (outsideFalse h i.1))

theorem selection_matches_restriction (q : ∀ i, P i ≃ Bool)
    (y : I → Bool) (S : Finset (ActiveSite y)) (e : Envs P Q) (he : insideFlag e = y) :
    basisEquiv q y S (selection (liftActivity y S) e
      (fun i hi => outsideFalse he ⟨i,liftActivity_feasible y S hi⟩)) =
      restriction (S := S) (physSpin q y e he) := rfl

def flagsMatrix (q : ∀ i, P i ≃ Bool) (y : I → Bool) (S : Finset (ActiveSite y))
    (A : Matrix (SectorIndex P (liftActivity y S)) (SectorIndex P (liftActivity y S)) ℂ) :
    Matrix (Spin S) (Spin S) ℂ := A.submatrix (basisEquiv q y S).symm (basisEquiv q y S).symm

theorem flagsMatrix_psd (q : ∀ i, P i ≃ Bool) (y : I → Bool) (S : Finset (ActiveSite y))
    {A : Matrix (SectorIndex P (liftActivity y S)) (SectorIndex P (liftActivity y S)) ℂ}
    (hA : A.PosSemidef) : (flagsMatrix q y S A).PosSemidef := hA.submatrix _

theorem flagsMatrix_trace (q : ∀ i, P i ≃ Bool) (y : I → Bool) (S : Finset (ActiveSite y))
    (A : Matrix (SectorIndex P (liftActivity y S)) (SectorIndex P (liftActivity y S)) ℂ) :
    (flagsMatrix q y S A).trace = A.trace := by
  unfold flagsMatrix Matrix.trace Matrix.diag
  exact Equiv.sum_comp (basisEquiv q y S).symm (fun i => A i i)

theorem idleFactor_correspondence (q : ∀ i, P i ≃ Bool)
    (y : I → Bool) (S : Finset (ActiveSite y)) (t : ∀ i, Env (P i) (Q i) → ℂ)
    (p : ActiveSite y → ℝ)
    (ht : ∀ i : ActiveSite y, ∀ a : P i.1,
      t i.1 (Sum.inl a) = spinProb p i (q i.1 a))
    (e f : Envs P Q) (he : insideFlag e=y) (hf : insideFlag f=y) :
    (∏ i, idleFactor t (liftActivity y S) e f i) =
      if restriction (S := (Finset.univ : Finset (ActiveSite y)) \ S) (physSpin q y e he) =
        restriction (S := (Finset.univ : Finset (ActiveSite y)) \ S) (physSpin q y f hf)
      then spinMass p (restriction (S := (Finset.univ : Finset (ActiveSite y)) \ S)
        (physSpin q y e he)) else 0 := by
  classical
  let T := (Finset.univ : Finset (ActiveSite y)) \ S
  let b : I → ℂ := fun i =>
    if hi : y i=true then
      if ⟨i,hi⟩ ∈ S then 1 else
        if e i=f i then spinProb p ⟨i,hi⟩ (q i (insideCoord (e i) (outsideFalse he ⟨i,hi⟩))) else 0
    else 1
  have hb i : idleFactor t (liftActivity y S) e f i = b i := by
    by_cases hy : y i=true
    · have hne := outsideFalse he ⟨i,hy⟩
      by_cases hi : (⟨i,hy⟩ : ActiveSite y) ∈ S
      · simp [idleFactor,liftActivity,b,hy,hi]
      · simp only [idleFactor,liftActivity,b,hy,dite_true,hi,decide_false,hne,Bool.false_or,
          Bool.false_eq_true,ite_false]
        congr 1
        exact (congrArg (t i) (insideCoord_inl (e i) hne).symm).trans (ht ⟨i,hy⟩ _)
    · have heo : outside (e i)=true := by
        have h := congrFun he i
        cases hx : y i <;> simp_all [insideFlag]
      simp [idleFactor,liftActivity,b,hy,heo]
  simp_rw [hb]
  let χ (i : ActiveSite y) := spinProb p i (q i.1 (insideCoord (e i.1) (outsideFalse he i)))
  have hprod : (∏ i, b i) = ∏ i : {j : ActiveSite y // j ∈ T},
      if e i.1.1 = f i.1.1 then χ i.1 else 0 := by
    rw [← Finset.prod_filter_of_ne (p := fun i => y i=true)]
    · rw [Finset.prod_subtype (p := fun i => y i=true) _ (fun i => Finset.mem_filter_univ i)]
      change (∏ i : ActiveSite y, b i.1) = _
      have hprod' : (∏ i : ActiveSite y, b i.1) = ∏ i ∈ T, b i.1 := by
        symm
        unfold T
        rw [Finset.sdiff_eq_filter]
        exact Finset.prod_filter_of_ne (fun i _ => by
          intro hne hin
          exact hne (by simp [b,i.2,hin]))
      rw [hprod',← Finset.prod_coe_sort]
      apply Finset.prod_congr rfl
      intro i _
      have hi : i.1 ∉ S := fun hx => (Finset.mem_sdiff.mp i.2).2 hx
      simp [b,χ,i.1.2,hi]
    · intro i _ hne
      by_contra hy
      exact hne (by simp [b,hy])
  rw [hprod]
  change _ = if restriction (S := T) (physSpin q y e he) =
    restriction (S := T) (physSpin q y f hf) then _ else _
  have ha (i : {j : ActiveSite y // j ∈ T}) :
      e i.1.1 = f i.1.1 ↔
        restriction (S := T) (physSpin q y e he) i =
          restriction (S := T) (physSpin q y f hf) i := by
    change e i.1.1 = f i.1.1 ↔ q i.1.1 _ = q i.1.1 _
    rw [Equiv.apply_eq_iff_eq]
    constructor
    · intro h
      have hh := (insideCoord_inl (e i.1.1) (outsideFalse he i.1)).trans
        (h.trans (insideCoord_inl (f i.1.1) (outsideFalse hf i.1)).symm)
      exact Sum.inl.inj hh
    · intro h
      exact (insideCoord_inl (e i.1.1) (outsideFalse he i.1)).symm.trans
        ((congrArg Sum.inl h).trans (insideCoord_inl (f i.1.1) (outsideFalse hf i.1)))
  by_cases hh : restriction (S := T) (physSpin q y e he) =
      restriction (S := T) (physSpin q y f hf)
  · simp only [hh,ite_true]
    unfold spinMass
    apply Finset.prod_congr rfl
    intro i _
    have heq := (ha i).2 (congrFun hh i)
    simp [heq,χ,physSpin,restriction]
  · have hn : ∃ i : {j : ActiveSite y // j ∈ T}, e i.1.1 ≠ f i.1.1 := by
      by_contra! hc
      exact hh (funext fun i => (ha i).1 (hc i))
    obtain ⟨i,hi⟩ := hn
    simp only [hh,ite_false]
    exact Finset.prod_eq_zero (f := fun i : {j : ActiveSite y // j ∈ T} =>
      if e i.1.1 = f i.1.1 then χ i.1 else 0) (Finset.mem_univ i) (by simp [hi])

/-- Exact transport: the actual physical normalized inside sector has the
same entries as Part I's weightedLiftHet in the fixed eigenbasis. -/
theorem liftedSector_eq_weightedLift (q : ∀ i, P i ≃ Bool)
    (y : I → Bool) (S : Finset (ActiveSite y)) (t : ∀ i, Env (P i) (Q i) → ℂ)
    (p : ActiveSite y → ℝ)
    (ht : ∀ i : ActiveSite y, ∀ a : P i.1,
      t i.1 (Sum.inl a) = spinProb p i (q i.1 a))
    (e f : Envs P Q) (he : insideFlag e=y) (hf : insideFlag f=y)
    (A : Matrix (SectorIndex P (liftActivity y S)) (SectorIndex P (liftActivity y S)) ℂ) :
    liftedSector t (liftActivity y S) A e f =
      weightedLiftHet p (Finset.subset_univ S) (flagsMatrix q y S A)
        (physSpin q y e he) (physSpin q y f hf) := by
  have hhe i hi := outsideFalse he (⟨i,liftActivity_feasible y S hi⟩ : ActiveSite y)
  have hhf i hi := outsideFalse hf (⟨i,liftActivity_feasible y S hi⟩ : ActiveSite y)
  rw [liftedSector_exact_entry _ _ _ _ _ hhe hhf,
    idleFactor_correspondence q y S t p ht e f he hf,weightedLift_entryHet]
  rw [←selection_matches_restriction q y S e he,←selection_matches_restriction q y S f hf]
  unfold flagsMatrix
  simp [ite_mul]

#print axioms liftedSector_eq_weightedLift
end PlatypusV2.PlaneQubitCoordinate

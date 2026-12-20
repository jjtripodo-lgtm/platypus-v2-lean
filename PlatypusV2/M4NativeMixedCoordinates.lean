module
public import PlatypusV2.M4NativeMixedPair
public import PlatypusV2.M4NativeMixedLabels

@[expose] public section

namespace PlatypusV2.M4NativeMixedPinch
open Finset Matrix PlaneSectorDensity
open HeterogeneousPlatypus PlatypusSectorAverage M4MixedSectors M4MixedFlowData M4PhysicalGibbs
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def toFull : OutMixed ι ≃ Full ι where
  toFun e := (fun i => e (some i.1),e none)
  invFun a i := match i with
    | none => a.2
    | some j => a.1 ⟨j, mem_univ _⟩
  left_inv e := by funext i; cases i <;> rfl
  right_inv a := by cases a; rfl

def activityOf (S : Finset (Option ι)) : Option ι → Bool := labels.symm S

theorem activity_mem (S : Finset (Option ι)) (i : Option ι) :
    activityOf S i = true ↔ i ∈ S := by simp [activityOf,labels]

theorem idle_nmem (S : Finset (Option ι)) (i : Option ι) :
    activityOf S i = false ↔ i ∉ S := by simp [activityOf,labels]

def activeQEq (S : Finset (Option ι)) (hq : none ∈ S) :
    SectorIndex Site (activityOf S) ≃ QSpin S.eraseNone where
  toFun a := (fun i => a ⟨some i.1,(activity_mem S _).mpr (mem_eraseNone.mp i.2)⟩,
    a ⟨none,(activity_mem S _).mpr hq⟩)
  invFun a i := match i with
    | ⟨none,_⟩ => a.2
    | ⟨some j,h⟩ => a.1 ⟨j,mem_eraseNone.mpr ((activity_mem S _).mp h)⟩
  left_inv a := by funext i; rcases i with ⟨i,h⟩; cases i <;> rfl
  right_inv a := by cases a; rfl

def activeBEq (S : Finset (Option ι)) (hq : none ∉ S) :
    SectorIndex Site (activityOf S) ≃ Spin S.eraseNone where
  toFun a i := a ⟨some i.1,(activity_mem S _).mpr (mem_eraseNone.mp i.2)⟩
  invFun a i := match i with
    | ⟨none,h⟩ => False.elim (hq ((activity_mem S _).mp h))
    | ⟨some j,h⟩ => a ⟨j,mem_eraseNone.mpr ((activity_mem S _).mp h)⟩
  left_inv a := by
    funext i
    rcases i with ⟨i,h⟩
    cases i
    · exact False.elim (hq ((activity_mem S _).mp h))
    · rfl
  right_inv a := by rfl

abbrev Rest (S : Finset (Option ι)) : Finset ι := univ \ S.eraseNone

def idleQEq (S : Finset (Option ι)) (hq : none ∈ S) :
    IdleIndex (activityOf S) ≃ Spin (Rest S) where
  toFun a i := a ⟨some i.1,(idle_nmem S _).mpr (fun h => (mem_sdiff.mp i.2).2 (mem_eraseNone.mpr h))⟩
  invFun a i := match i with
    | ⟨none,h⟩ => False.elim ((idle_nmem S _).mp h hq)
    | ⟨some j,h⟩ => a ⟨j,mem_sdiff.mpr ⟨mem_univ _,fun hj => (idle_nmem S _).mp h (mem_eraseNone.mp hj)⟩⟩
  left_inv a := by
    funext i
    rcases i with ⟨i,h⟩
    cases i
    · exact False.elim ((idle_nmem S _).mp h hq)
    · rfl
  right_inv a := by rfl

def idleBEq (S : Finset (Option ι)) (hq : none ∉ S) :
    IdleIndex (activityOf S) ≃ QSpin (Rest S) where
  toFun a := (fun i => a ⟨some i.1,(idle_nmem S _).mpr (fun h => (mem_sdiff.mp i.2).2 (mem_eraseNone.mpr h))⟩,
    a ⟨none,(idle_nmem S _).mpr hq⟩)
  invFun a i := match i with
    | ⟨none,_⟩ => a.2
    | ⟨some j,h⟩ => a.1 ⟨j,mem_sdiff.mpr ⟨mem_univ _,fun hj => (idle_nmem S _).mp h (mem_eraseNone.mp hj)⟩⟩
  left_inv a := by funext i; rcases i with ⟨i,h⟩; cases i <;> rfl
  right_inv a := by cases a; rfl

theorem joinQ_coordinate (S : Finset (Option ι)) (hq : none ∈ S)
    (a : QSpin S.eraseNone) (b : Spin (Rest S)) :
    toFull (joinWord (activityOf S) ((activeQEq S hq).symm a) ((idleQEq S hq).symm b)) =
      (amalgam a.1 b,a.2) := by
  apply Prod.ext
  · funext i
    change joinWord _ _ _ (some i.1) = amalgam _ _ i
    by_cases hi : i.1 ∈ S.eraseNone
    · have hh := (activity_mem S (some i.1)).mpr (mem_eraseNone.mp hi)
      simp [joinWord,hh,amalgam,hi,activeQEq]
    · have hh : activityOf S (some i.1) ≠ true :=
        fun h => hi (mem_eraseNone.mpr ((activity_mem S _).mp h))
      simp [joinWord,hh,amalgam,hi,idleQEq]
      rfl
  · have hh := (activity_mem S none).mpr hq
    simp [toFull,joinWord,hh,activeQEq]

theorem joinB_coordinate (S : Finset (Option ι)) (hq : none ∉ S)
    (a : Spin S.eraseNone) (b : QSpin (Rest S)) :
    toFull (joinWord (activityOf S) ((activeBEq S hq).symm a) ((idleBEq S hq).symm b)) =
      (amalgam a b.1,b.2) := by
  apply Prod.ext
  · funext i
    change joinWord _ _ _ (some i.1) = amalgam _ _ i
    by_cases hi : i.1 ∈ S.eraseNone
    · have hh := (activity_mem S (some i.1)).mpr (mem_eraseNone.mp hi)
      simp [joinWord,hh,amalgam,hi,activeBEq]
      rfl
    · have hh : activityOf S (some i.1) ≠ true :=
        fun h => hi (mem_eraseNone.mpr ((activity_mem S _).mp h))
      simp [joinWord,hh,amalgam,hi,idleBEq]
  · have hh : activityOf S none ≠ true := fun h => hq ((activity_mem S _).mp h)
    simp [toFull,joinWord,hh,idleBEq]

theorem outsideMass_option (p : ι → ℝ) (S : Finset (Option ι))
    (k : IdleIndex (activityOf S)) :
    outsideMass p (activityOf S) k =
      (if none ∉ S then (1/3:ℂ) else 1) * (∏ j : {i // i ∈ Rest S},
        (siteProb p (some j.1) (k ⟨some j.1,(idle_nmem S _).mpr
          (fun h => (mem_sdiff.mp j.2).2 (mem_eraseNone.mpr h))⟩) : ℂ)) := by
  classical
  let f (i : Option ι) : ℂ :=
    if h : i ∉ S then (siteProb p i (k ⟨i,(idle_nmem S _).mpr h⟩) : ℂ) else 1
  have hf : outsideMass p (activityOf S) k = ∏ i, f i := by
    unfold outsideMass
    rw [← Finset.prod_filter_of_ne (p := fun i => activityOf S i=false)]
    · rw [Finset.prod_subtype (p := fun i => activityOf S i=false) _ (fun i => mem_filter_univ i)]
      apply prod_congr rfl
      intro i _
      simp [f,(idle_nmem S _).mp i.2]
    · intro i _ hi
      by_contra hh
      have hh' : i ∈ S := by simpa [idle_nmem] using hh
      exact hi (dite_eq_right (not_not.mpr hh'))
  rw [hf,Fintype.prod_option]
  congr 1
  · simp [f,siteProb]
  · rw [← Finset.prod_filter_of_ne (p := fun i => i ∈ Rest S)]
    · rw [Finset.prod_subtype (p := fun i => i ∈ Rest S) _ (fun i => mem_filter_univ i)]
      apply prod_congr rfl
      intro i _
      simp [f,show some i.1 ∉ S from fun h => (mem_sdiff.mp i.2).2 (mem_eraseNone.mpr h)]
    · intro i _ hi
      by_contra hh
      have hh' : some i ∈ S := by
        by_contra hi'
        exact hh (mem_sdiff.mpr ⟨mem_univ _,fun h => hi' (mem_eraseNone.mp h)⟩)
      exact hi (dite_eq_right (not_not.mpr hh'))

theorem outsideMass_q (p : ι → ℝ) (S : Finset (Option ι)) (hq : none ∈ S)
    (k : Spin (Rest S)) :
    outsideMass p (activityOf S) ((idleQEq S hq).symm k) = spinMass p k := by
  rw [outsideMass_option]
  simp [hq,spinMass,spinProb,siteProb,idleQEq]
  rfl

theorem outsideMass_b (p : ι → ℝ) (S : Finset (Option ι)) (hq : none ∉ S)
    (k : QSpin (Rest S)) :
    outsideMass p (activityOf S) ((idleBEq S hq).symm k) = (1/3:ℂ)*spinMass p k.1 := by
  rw [outsideMass_option]
  simp [hq,spinMass,spinProb,siteProb,idleBEq]

theorem nativeAverage_q (p : ι → ℝ) (S : Finset (Option ι)) (hq : none ∈ S)
    (H : Matrix (Full ι) (Full ι) ℂ) :
    (nativeAverage p (activityOf S) (H.submatrix toFull toFull)).submatrix
      (activeQEq S hq).symm (activeQEq S hq).symm = qSectorAverage p H := by
  ext a b
  simp only [nativeAverage,Matrix.submatrix_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,qSectorAverage,biasedSectorAverage]
  rw [← (Equiv.sum_comp (idleQEq S hq).symm)]
  apply sum_congr rfl
  intro k _
  rw [outsideMass_q,joinQ_coordinate,joinQ_coordinate]

theorem nativeAverage_b (p : ι → ℝ) (S : Finset (Option ι)) (hq : none ∉ S)
    (H : Matrix (Full ι) (Full ι) ℂ) :
    (nativeAverage p (activityOf S) (H.submatrix toFull toFull)).submatrix
      (activeBEq S hq).symm (activeBEq S hq).symm =
        biasedSectorAverage p (flatExpect H) := by
  ext a b
  simp only [nativeAverage,Matrix.submatrix_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,biasedSectorAverage]
  rw [← (Equiv.sum_comp (idleBEq S hq).symm),Fintype.sum_prod_type]
  apply sum_congr rfl
  intro k _
  simp_rw [outsideMass_b,joinB_coordinate,flatExpect,Finset.mul_sum]
  apply sum_congr rfl
  intro q _
  ring

#print axioms nativeAverage_q
#print axioms nativeAverage_b
#print axioms joinQ_coordinate
#print axioms joinB_coordinate
end PlatypusV2.M4NativeMixedPinch

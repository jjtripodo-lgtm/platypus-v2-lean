module
public import PlatypusV2.M4NativeMixedEnvironment
public import PlatypusSectorEnsemble

@[expose] public section

namespace PlatypusV2.M4NativeMixedPinch
open Matrix Finset PlanePhysicalFlags PlaneSectorDensity PlanePhysicalPinch
open PlatypusSectorEnsemble PlatypusConcreteBudget
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

abbrev IdleIndex (z : Option ι → Bool) := (i : {i : Option ι // z i = false}) → Site i.1

def idleRestrict (z : Option ι → Bool) (e : OutMixed ι) : IdleIndex z :=
  fun i => e i.1

def joinWord (z : Option ι → Bool) (a : SectorIndex Site z) (b : IdleIndex z) : OutMixed ι :=
  fun i => if h : z i=true then a ⟨i,h⟩ else b ⟨i,by cases hz : z i <;> simp_all⟩

def wordSplit (z : Option ι → Bool) : OutMixed ι ≃ SectorIndex Site z × IdleIndex z where
  toFun e := (activeRestrict z e,idleRestrict z e)
  invFun x := joinWord z x.1 x.2
  left_inv e := by
    funext i
    cases h : z i <;> simp [joinWord,h,activeRestrict,idleRestrict]
  right_inv x := by
    apply Prod.ext
    · funext i
      simp [joinWord,activeRestrict,i.2]
    · funext i
      simp [joinWord,idleRestrict,i.2]

noncomputable def outsideMass (p : ι → ℝ) (z : Option ι → Bool) (k : IdleIndex z) : ℂ :=
  ∏ i, siteProb p i.1 (k i)

omit [DecidableEq ι] in
theorem idleWeight_eq (p : ι → ℝ) (z : Option ι → Bool) (e f : OutMixed ι) :
    idleWeight p z e f =
      if idleRestrict z e = idleRestrict z f then outsideMass p z (idleRestrict z e) else 0 := by
  by_cases h : idleRestrict z e = idleRestrict z f
  · rw [ite_eq_left h]
    let g i := if z i=false then (siteProb p i (e i) : ℂ) else 1
    have hg : idleWeight p z e f = ∏ i, g i := by
      unfold idleWeight
      apply prod_congr rfl
      intro i _
      cases hi : z i
      · have he : e i = f i := congrFun h ⟨i,hi⟩
        simp [g,hi,he]
      · simp [g,hi]
    rw [hg,← Finset.prod_filter_of_ne (p := fun i => z i=false)]
    · rw [Finset.prod_subtype (p := fun i => z i=false)
        (univ.filter (fun i => z i=false)) (fun i => mem_filter_univ i)]
      unfold outsideMass
      apply prod_congr rfl
      intro i _
      simp [g,i.2,idleRestrict]
    · intro i _ hi
      by_contra hfalse
      exact hi (ite_eq_right hfalse)
  · rw [ite_eq_right h]
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    unfold idleWeight
    apply prod_eq_zero (mem_univ i.1)
    simp [i.2,show e i.1 ≠ f i.1 from hi]

noncomputable def nativeAverage (p : ι → ℝ) (z : Option ι → Bool)
    (H : Matrix (OutMixed ι) (OutMixed ι) ℂ) :
    Matrix (SectorIndex Site z) (SectorIndex Site z) ℂ :=
  ∑ k : IdleIndex z, outsideMass p z k • H.submatrix (fun i => joinWord z i k) (fun i => joinWord z i k)

noncomputable def nativeLift (p : ι → ℝ) (z : Option ι → Bool)
    (W : Matrix (SectorIndex Site z) (SectorIndex Site z) ℂ) :
    Matrix (OutMixed ι) (OutMixed ι) ℂ :=
  (blockDiagonal (fun k : IdleIndex z => outsideMass p z k • W)).submatrix
    (wordSplit z) (wordSplit z)

omit [DecidableEq ι] in
theorem nativeLift_entry (p : ι → ℝ) (z : Option ι → Bool)
    (W : Matrix (SectorIndex Site z) (SectorIndex Site z) ℂ) (e f : OutMixed ι) :
    nativeLift p z W e f = idleWeight p z e f *
      W (activeRestrict z e) (activeRestrict z f) := by
  rw [idleWeight_eq]
  simp only [nativeLift,Matrix.submatrix_apply,blockDiagonal_apply,wordSplit,Matrix.smul_apply,smul_eq_mul]
  change (if idleRestrict z e = idleRestrict z f then outsideMass p z (idleRestrict z e) *
    W (activeRestrict z e) (activeRestrict z f) else 0) = _
  split <;> simp

theorem physical_environment_decomposition (p : ι → ℝ)
    (hp : ∀ j, p j ∈ Set.Icc (0:ℝ) 1)
    (ρ : Matrix (InMixed ι) (InMixed ι) ℂ) :
    Matrix.submatrix (tensorEnv (reset p) ρ) inEnv inEnv =
      ∑ z : Option ι → Bool, nativeLift p z (restricted z ρ) := by
  ext e f
  change tensorEnv (reset p) ρ (inEnv e) (inEnv f) = _
  simpa only [Matrix.sum_apply,nativeLift_entry] using
    native_environment_entry p hp ρ e f

omit [Fintype ι] [DecidableEq ι] in
theorem varies_fiber_mul {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    (W : Y → Matrix X X ℂ) (Z : Matrix (X × Y) (X × Y) ℂ) (k : Y) :
    blockFiber (blockDiagonal W * Z) k = W k * blockFiber Z k := by
  ext i j
  simp only [blockFiber,Matrix.mul_apply,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro x _
  simp [blockDiagonal_apply]

theorem native_pair (p : ι → ℝ) (z : Option ι → Bool)
    (W : Matrix (SectorIndex Site z) (SectorIndex Site z) ℂ)
    (H : Matrix (OutMixed ι) (OutMixed ι) ℂ) :
    (nativeLift p z W * H).trace = (W * nativeAverage p z H).trace := by
  let Z := H.submatrix (wordSplit z).symm (wordSplit z).symm
  have hh : H = Z.submatrix (wordSplit z) (wordSplit z) := by
    ext a b
    simp [Z]
  have he (k : IdleIndex z) :
      blockFiber Z k=H.submatrix (fun i => joinWord z i k) (fun i => joinWord z i k) := rfl
  unfold nativeLift
  conv_lhs => rw [hh,submatrix_mul_equiv,trace_reindex]
  rw [trace_fiber]
  simp only [Matrix.trace_smul,Matrix.mul_sum,
    Matrix.mul_smul,Matrix.trace_sum,smul_eq_mul,nativeAverage]
  apply sum_congr rfl
  intro k _
  rw [varies_fiber_mul]
  simp [Matrix.trace_smul,he]

#print axioms physical_environment_decomposition
#print axioms native_pair
end PlatypusV2.M4NativeMixedPinch

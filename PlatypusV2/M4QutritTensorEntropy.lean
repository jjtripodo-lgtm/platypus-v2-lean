module
public import PlatypusV2.M4QutritReferenceBase
public import PlatypusV2.M4RetainedQubitSum

@[expose] public section

namespace PlatypusV2.M4QutritTensorEntropy
open Matrix PlatypusConcreteBudget PlatypusSurvivingBlocks HeterogeneousPlatypus
open PlatypusTraceExpVariational
open PlatypusV2.M4PhysicalGibbs PlatypusV2.M4PhysicalSurvival
open PlatypusV2.M4QutritReferenceBase PlatypusV2.M4QutritProfile PlatypusV2.M4RetainedCovariance
open PlatypusV2.M4RetainedQubitSum PlatypusV2.M4RetainedQubitActual PlatypusV2.M4RemovedActual
open PlatypusV2.M4PhysicalConditionals
open scoped ComplexOrder
variable {R : Type*} [Fintype R] [DecidableEq R] [Nonempty R]

abbrev QIndex (R : Type*) (n : ℕ) := (R × Config n) × Fin 3

def liftPack {n : ℕ} (j : Fin (n+1)) : (QIndex R n × Bool) ≃ QIndex R (n+1) where
  toFun x := ((x.1.1.1,pack j (x.1.1.2,x.2)),x.1.2)
  invFun x := (((x.1.1,((pack j).symm x.1.2).1),x.2),((pack j).symm x.1.2).2)
  left_inv := by rintro ⟨⟨⟨r,s⟩,q⟩,b⟩; simp
  right_inv := by rintro ⟨⟨r,s⟩,q⟩; simp

def liftPackRef {n : ℕ} (j : Fin (n+1)) :
    ((R × Config n) × Bool) ≃ (R × Config (n+1)) where
  toFun x := (x.1.1,pack j (x.1.2,x.2))
  invFun x := ((x.1,((pack j).symm x.2).1),((pack j).symm x.2).2)
  left_inv := by rintro ⟨⟨r,s⟩,b⟩; simp
  right_inv := by rintro ⟨r,s⟩; simp

def headView {n : ℕ} : (QIndex R n × Fin 2) ≃ QIndex R (n+1) :=
  ((Equiv.refl (QIndex R n)).prodCongr fixedLabels.symm).trans (liftPack 0)

def headViewRef {n : ℕ} : ((R × Config n) × Fin 2) ≃ (R × Config (n+1)) :=
  ((Equiv.refl (R × Config n)).prodCongr fixedLabels.symm).trans (liftPackRef 0)

omit [Fintype R] [DecidableEq R] [Nonempty R] in
theorem headView_ref (n : ℕ) :
    (swapAxis (ι := R × Config n)).trans headView =
      (headViewRef (R := R) (n := n)).prodCongr (Equiv.refl (Fin 3)) := by
  ext x <;> rfl

noncomputable def siteScore : (n : ℕ) → {A : Matrix (QIndex R n) (QIndex R n) ℂ} →
    A.PosDef → Fin n → ℝ → ℝ
  | 0, _, _, j, _ => Fin.elim0 j
  | _+1, _, hA, j, p => biasedGeom p (hA.submatrix (liftPack j).injective)

omit [Fintype R] [DecidableEq R] [Nonempty R] in
theorem lift_packing_coherence {n : ℕ} (j : Fin (n+1))
    (x : ((QIndex R n × Bool) × Bool)) :
    liftPack (R := R) (0 : Fin (n+2)) (liftPack j (x.1.1,x.2),x.1.2) =
      liftPack j.succ (liftPack 0 x.1,x.2) := by
  rcases x with ⟨⟨⟨⟨r,s⟩,q⟩,b⟩,c⟩
  have h := packing_coherence j s b c
  change ((r,pack 0 (pack j (s,c),b)),q) = ((r,pack j.succ (pack 0 (s,b),c)),q)
  rw [← h]
  rfl

omit [Nonempty R] in
theorem packed_retained_score {n : ℕ} (j : Fin (n+1))
    {A : Matrix (QIndex R (n+2)) (QIndex R (n+2)) ℂ} (hA : A.PosDef) (p : ℝ) :
    let _ρ := A.submatrix (headView (R := R)) headView
    let hρ := hA.submatrix (headView (R := R)).injective
    retainedQubitScore p (selectQubit_pd (liftPack j) hρ) = siteScore (n+2) hA j.succ p := by
  dsimp only
  let ρ := A.submatrix (headView (R := R)) headView
  let hρ := hA.submatrix (headView (R := R)).injective
  let B := A.submatrix (liftPack (R := R) j.succ) (liftPack j.succ)
  have hB := hA.submatrix (liftPack (R := R) j.succ).injective
  let E := (liftPack (R := R) (0 : Fin (n+1))).prodCongr (Equiv.refl Bool)
  have he : (inResetBasis (selectQubit (liftPack (R := R) j) ρ)).submatrix swapSites swapSites =
      B.submatrix E E := by
    ext i k
    rcases i with ⟨⟨x,b⟩,c⟩
    rcases k with ⟨⟨y,d⟩,f⟩
    have hx := lift_packing_coherence (R := R) j ((x,b),c)
    have hy := lift_packing_coherence (R := R) j ((y,d),f)
    simp [inResetBasis,selectQubit,headView,swapSites,E,B,ρ,hx,hy]
  unfold retainedQubitScore
  rw [biasedGeom_congr _ _ (hB.submatrix E.injective) he]
  exact biasedGeom_reindex_rest p (liftPack (R := R) 0) hB

theorem physical_qutrit_tensor_entropy (n : ℕ)
    {A : Matrix (QIndex R n) (QIndex R n) ℂ} (hA : A.PosDef) (ht : A.trace = 1)
    (p : Fin n → ℝ) (hp : ∀ j, 1/2 ≤ p j) (hp1 : ∀ j, p j < 1) :
    fQ (physicalGibbs A) + (∑ j, biasedCost (p j) (siteScore n hA j (p j))) ≤
      matEntropy hA.isHermitian := by
  induction n with
  | zero =>
    simpa using qutrit_with_reference_entropy hA ht
  | succ n ih =>
    let E : (QIndex R n × Fin 2) ≃ QIndex R (n+1) := headView
    let ρ := A.submatrix E E
    have hρ := hA.submatrix E.injective
    have hrt : ρ.trace = 1 := (trace_reindex A E).trans ht
    have hQ : physicalGibbs (ρ.submatrix swapAxis swapAxis) = physicalGibbs A := by
      have he : ρ.submatrix swapAxis swapAxis =
          A.submatrix ((headViewRef (R := R) (n := n)).prodCongr (Equiv.refl (Fin 3)))
            ((headViewRef (R := R) (n := n)).prodCongr (Equiv.refl (Fin 3))) := by
        rw [show ρ.submatrix swapAxis swapAxis =
          A.submatrix ((swapAxis (ι := R × Config n)).trans E)
            ((swapAxis (ι := R × Config n)).trans E) by rfl]
        exact congrArg (fun e : ((R × Config n) × Fin 2) × Fin 3 ≃ QIndex R (n+1) =>
          A.submatrix e e) (headView_ref n)
      rw [he]
      exact physicalGibbs_ref_reindex headViewRef hA
    have hE := entropy_reindex hA.isHermitian E hρ.isHermitian
    have hHead (q : ℝ) : biasedGeom q (inResetBasis_posDef hρ) =
        siteScore (n+1) hA 0 q := by
      apply biasedGeom_congr q (inResetBasis_posDef hρ) (hA.submatrix (liftPack (R := R) 0).injective)
      ext ⟨i,b⟩ ⟨j,c⟩
      simp [inResetBasis,E,headView]
    rw [Fin.sum_univ_succ]
    cases n with
    | zero =>
      let sel : Fin 0 → ((Unit × Bool) ≃ QIndex R 0) := Fin.elim0
      have hi (v : Bloch) : fQ (physicalGibbs (normalizedConditional ρ v)) +
          (∑ j : Fin 0, biasedCost (p j.succ)
            (biasedGeom (p j.succ) ((normalizedConditional_posDef hρ v).submatrix (sel j).injective))) ≤
          matEntropy (normalizedConditional_posDef hρ v).isHermitian := by
        simpa using qutrit_with_reference_entropy (normalizedConditional_posDef hρ v)
          (normalizedConditional_trace hρ v)
      have hh := physical_qutrit_entropy_induction_step sel (fun j => p j.succ)
        (fun j => hp j.succ) (fun j => hp1 j.succ) hρ hrt (hp 0) (hp1 0)
        (fun v _ _ => hi v)
      rw [hHead,hQ,hE] at hh
      simp only [Finset.univ_eq_empty,Finset.sum_empty,add_zero] at hh ⊢
      linarith
    | succ k =>
      let sel : Fin (k+1) → ((QIndex R k × Bool) ≃ QIndex R (k+1)) := liftPack
      have hi (v : Bloch) := ih (normalizedConditional_posDef hρ v) (normalizedConditional_trace hρ v)
        (fun j => p j.succ) (fun j => hp j.succ) (fun j => hp1 j.succ)
      have hh := physical_qutrit_entropy_induction_step sel (fun j => p j.succ)
        (fun j => hp j.succ) (fun j => hp1 j.succ) hρ hrt (hp 0) (hp1 0)
        (fun v _ _ => hi v)
      have htail : (∑ j : Fin (k+1), biasedCost (p j.succ)
          (retainedQubitScore (p j.succ) (selectQubit_pd (sel j) hρ))) =
          ∑ j : Fin (k+1), biasedCost (p j.succ) (siteScore (k+2) hA j.succ (p j.succ)) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [packed_retained_score j hA (p j.succ)]
      rw [hHead,hQ,hE,htail] at hh
      linarith

#print axioms physical_qutrit_tensor_entropy
#print axioms packed_retained_score
end PlatypusV2.M4QutritTensorEntropy

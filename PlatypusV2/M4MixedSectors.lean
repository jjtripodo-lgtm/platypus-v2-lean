module
public import PlatypusV2.M4QutritThermal
public import PlatypusV2.M4QutritTensorEntropy

@[expose] public section

namespace PlatypusV2.M4MixedSectors
open Matrix Finset HeterogeneousPlatypus PlatypusSectorAverage PlatypusSectorErase
open PlatypusV2.M4PhysicalGibbs PlatypusV2.M4QutritThermal
open PlatypusInertiaResolvent PlatypusPauliBlocks PlatypusThermalWeight PlatypusThermalSite
open PlatypusGibbsDensity PlatypusTraceExpVariational PlatypusOneSiteBudget
open scoped ComplexOrder

variable {ι : Type*} [DecidableEq ι]

abbrev QSpin (S : Finset ι) := Spin S × Fin 3

noncomputable def qSectorAverage (p : ι → ℝ) {S U : Finset ι}
    (H : Matrix (QSpin U) (QSpin U) ℂ) : Matrix (QSpin S) (QSpin S) ℂ :=
  fun a b => biasedSectorAverage p (S := S) (fun i j => H (i,a.2) (j,b.2)) a.1 b.1

theorem qSectorAverage_herm (p : ι → ℝ) {S U : Finset ι}
    {H : Matrix (QSpin U) (QSpin U) ℂ} (hH : H.IsHermitian) :
    (qSectorAverage p (S := S) H).IsHermitian := by
  ext a b
  change star (∑ c : Spin (U \ S), spinMass p c * H (amalgam b.1 c,b.2) (amalgam a.1 c,a.2)) = _
  rw [star_sum]
  apply Finset.sum_congr rfl
  intro c _
  rw [star_mul,spinMass_star,hH.apply,mul_comm]

def qPackErase {S : Finset ι} {i : ι} (hi : i ∈ S) :
    (QSpin (S.erase i) × Bool) ≃ QSpin S where
  toFun a := (packErase hi (a.1.1,a.2),a.1.2)
  invFun a := (((packErase hi).symm a.1 |>.1,a.2),(packErase hi).symm a.1 |>.2)
  left_inv := by rintro ⟨⟨a,q⟩,b⟩; simp
  right_inv := by rintro ⟨a,q⟩; simp

theorem qSectorAverage_remove (p : ι → ℝ) {S U : Finset ι} (hSU : S ⊆ U)
    {i : ι} (hi : i ∈ S) (H : Matrix (QSpin U) (QSpin U) ℂ) :
    qSectorAverage p (S := S.erase i) H =
      biasedSiteAverage (p i) ((qSectorAverage p (S := S) H).submatrix
        (qPackErase hi) (qPackErase hi)) := by
  ext ⟨a,q⟩ ⟨b,r⟩
  exact congrFun (congrFun (biasedSectorAverage_remove p hSU hi
    (fun i j => H (i,q) (j,r))) a) b

theorem qSectorAverage_full (p : ι → ℝ) {S : Finset ι}
    (H : Matrix (QSpin S) (QSpin S) ℂ) : qSectorAverage p H = H := by
  ext ⟨a,q⟩ ⟨b,r⟩
  exact congrFun (congrFun (biasedSectorAverage_full p (fun i j => H (i,q) (j,r))) a) b

theorem flatExpect_qSectorAverage (p : ι → ℝ) {S U : Finset ι}
    (H : Matrix (QSpin U) (QSpin U) ℂ) :
    flatExpect (qSectorAverage p (S := S) H) = biasedSectorAverage p (flatExpect H) := by
  ext i j
  simp only [qSectorAverage,flatExpect,biasedSectorAverage]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro q _
  ring

noncomputable def qSectorGeomHet (p : ℝ) {S : Finset ι} {A : Matrix (QSpin S) (QSpin S) ℂ}
    (hA : A.PosDef) (i : {i // i ∈ S}) :=
  biasedGeom p (hA.submatrix (qPackErase i.2).injective)

theorem qSectorThermal_qubit_pair (p : ι → ℝ) {S U : Finset ι} (hSU : S ⊆ U)
    {H : Matrix (QSpin U) (QSpin U) ℂ} (hH : H.IsHermitian)
    (i : {i // i ∈ S}) (r : ℝ) :
    thermalWeight (qSectorAverage_herm p (S := S.erase i.1) hH) r =
      thermalWeight (qSectorAverage_herm p (S := S) hH) r *
      (qSectorGeomHet (p i.1) (gibbs_pd (smul_hermitian (qSectorAverage_herm p (S := S) hH)
        (1/r))) i)^r := by
  let A := qSectorAverage_herm p (S := S) hH
  let B := qSectorAverage_herm p (S := S.erase i.1) hH
  let e := qPackErase i.2
  let hsub := A.submatrix e
  have hrem := qSectorAverage_remove p hSU i.2 H
  have hh := biased_gibbs_softTop (p i.1) hsub r
  have hEq : thermalWeight B r = thermalWeight (biasedSiteAverage_herm (p i.1) hsub) r := by
    unfold thermalWeight
    rw [traceExp_congr _ _ (by rw [hrem])]
  rw [hEq,←hh]
  have hW := thermalWeight_reindex A e hsub r
  rw [hW]
  unfold qSectorGeomHet
  have hg := gibbs_reindex (smul_hermitian A (1/r)) e (smul_hermitian hsub (1/r))
  exact congrArg (fun x : ℝ => thermalWeight A r * x^r)
    (biasedGeom_congr _ _ _ hg)

theorem qSectorThermal_qutrit_pair (p : ι → ℝ) {S U : Finset ι}
    {H : Matrix (QSpin U) (QSpin U) ℂ} (hH : H.IsHermitian) (r : ℝ) :
    thermalWeight (biasedSectorAverage_herm p (S := S) (flatExpect_hermitian hH)) r =
      thermalWeight (qSectorAverage_herm p (S := S) hH) r *
      (physicalGibbs (gibbs (smul_hermitian (qSectorAverage_herm p (S := S) hH) (1/r))))^r := by
  have hh := qutrit_gibbs_softTop (qSectorAverage_herm p (S := S) hH) r
  refine (show thermalWeight (biasedSectorAverage_herm p (S := S) (flatExpect_hermitian hH)) r =
      thermalWeight (flatExpect_hermitian (qSectorAverage_herm p (S := S) hH)) r by
    unfold thermalWeight
    rw [traceExp_congr _ _ (congrArg (fun X => ((1/r:ℝ):ℂ) • X)
      (flatExpect_qSectorAverage p (S := S) H).symm)]).trans hh

open PlatypusConcreteBudget PlatypusSectorBudget
open PlatypusV2.M4QutritTensorEntropy PlatypusV2.M4RetainedQubitSum
open PlatypusV2.M4QutritProfile PlatypusV2.M4RetainedCovariance

def qSpinRename {S : Finset ι} {n : ℕ} (e : Fin n ≃ {i // i ∈ S}) :
    QIndex Unit n ≃ QSpin S :=
  (((Equiv.punitProd (Config n)).trans (spinRename e))).prodCongr (Equiv.refl (Fin 3))

theorem qSectorGeom_config (p : ℝ) {S : Finset ι} {n : ℕ} (e : Fin (n+1) ≃ {i // i ∈ S})
    {A : Matrix (QSpin S) (QSpin S) ℂ} (hA : A.PosDef) (j : Fin (n+1)) :
    siteScore (n+1) (hA.submatrix (qSpinRename e).injective) j p = qSectorGeomHet p hA (e j) := by
  let f := (qSpinRename (eraseIndex e j)).prodCongr (Equiv.refl Bool)
  let B := A.submatrix (qPackErase (e j).2) (qPackErase (e j).2)
  have hB := hA.submatrix (qPackErase (e j).2).injective
  have he : ((A.submatrix (qSpinRename e) (qSpinRename e)).submatrix (liftPack j) (liftPack j)) =
      B.submatrix f f := by
    ext ⟨⟨⟨r,x⟩,q⟩,b⟩ ⟨⟨⟨s,y⟩,z⟩,c⟩
    change A (spinRename e (pack j (x,b)),q) (spinRename e (pack j (y,c)),z) =
      A (packErase (e j).2 (spinRename (eraseIndex e j) x,b),q)
        (packErase (e j).2 (spinRename (eraseIndex e j) y,c),z)
    rw [spin_pack_agree,spin_pack_agree]
  change biasedGeom p _ = biasedGeom p hB
  rw [biasedGeom_congr p _ (hB.submatrix f.injective) he]
  exact biasedGeom_reindex_rest p (qSpinRename (eraseIndex e j)) hB

theorem qSectorEntropyHet_budget (p : ι → ℝ) {S : Finset ι}
    {A : Matrix (QSpin S) (QSpin S) ℂ} (hA : A.PosDef) (htr : A.trace = 1)
    (hp : ∀ i, 1/2 ≤ p i) (hp1 : ∀ i, p i < 1) :
    fQ (physicalGibbs A) + ∑ i : {j // j ∈ S}, biasedCost (p i.1) (qSectorGeomHet (p i.1) hA i) ≤
      matEntropy hA.isHermitian := by
  let n := Fintype.card {i // i ∈ S}
  let e : Fin n ≃ {i // i ∈ S} := (Fintype.equivFin _).symm
  let E := qSpinRename e
  have hM := hA.submatrix E.injective
  have htM := (trace_reindex A E).trans htr
  have h := physical_qutrit_tensor_entropy n hM htM (fun j => p (e j).1)
    (fun _ => hp _) (fun _ => hp1 _)
  have hcost (m : ℕ) (e' : Fin m ≃ {i // i ∈ S}) (j : Fin m) :
      siteScore m (hA.submatrix (qSpinRename e').injective) j (p (e' j).1) =
        qSectorGeomHet (p (e' j).1) hA (e' j) := by
    cases m with
    | zero => exact Fin.elim0 j
    | succ m => exact qSectorGeom_config _ e' hA j
  have hsum : (∑ j : Fin n, biasedCost (p (e j).1) (siteScore n hM j (p (e j).1))) =
      ∑ i : {j // j ∈ S}, biasedCost (p i.1) (qSectorGeomHet (p i.1) hA i) := by
    apply Fintype.sum_equiv e
    intro j
    rw [hcost n e j]
  have hq : physicalGibbs (A.submatrix E E) = physicalGibbs A :=
    physicalGibbs_ref_reindex (((Equiv.punitProd (Config n)).trans (spinRename e))) hA
  rw [hq,hsum,entropy_reindex hA.isHermitian E hM.isHermitian] at h
  exact h

#print axioms qSectorEntropyHet_budget
#print axioms qSectorThermal_qubit_pair
#print axioms qSectorThermal_qutrit_pair
end PlatypusV2.M4MixedSectors

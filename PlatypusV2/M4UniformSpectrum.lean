module
public import PlatypusV2.M4RetainedDPI
public import PlatypusV2.M4TraceRearrangement
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section

namespace PlatypusV2.M4UniformSpectrum
open Matrix Polynomial PlatypusV2.M4RetainedDPI
open PlatypusMatrixLogWeights PlatypusSpectralComposition PlatypusDiagonalFunctional
open PlatypusUnitaryEntropy
open scoped ComplexOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def orderedSlots : Fin (Fintype.card (ι × Fin 3)) ≃
    (Fin (Fintype.card ι) × Fin 3) :=
  (finCongr (by simp)).trans finProdFinEquiv.symm

omit [DecidableEq ι] in
theorem orderedSlots_first_monotone :
    Monotone (fun i => ((orderedSlots (ι := ι)) i).1) := by
  intro i j hij
  change (i.val/3 : ℕ) ≤ j.val/3
  exact Nat.div_le_div_right hij

theorem uniformLift_spectrum_sorted {W : Matrix ι ι ℂ} (hW : W.PosDef) :
    (uniformLift_pd hW).isHermitian.eigenvalues₀ =
      fun i => (hW.isHermitian.eigenvalues₀ ((orderedSlots (ι := ι)) i).1)/3 := by
  let h := hW.isHermitian
  let U : Matrix ι ι ℂ := h.eigenvectorUnitary
  let K := blockDiagonal (fun _ : Fin 3 => U)
  let D := blockDiagonal (fun _ : Fin 3 => ((1/3:ℝ):ℂ) • rd h.eigenvalues)
  have hU : Uᴴ*U=1 := star_left h
  have hK : Kᴴ*K=1 := by
    dsimp [K]
    rw [blockDiagonal_conjTranspose,←blockDiagonal_mul]
    simp only [hU]
    exact blockDiagonal_one
  have hWform : W = U*rd h.eigenvalues*Uᴴ :=
    (spectralMatrix_id h).symm.trans (form_eq h id)
  have hEq : uniformLift W = K*D*Kᴴ := by
    dsimp [K,D]
    rw [blockDiagonal_conjTranspose,←blockDiagonal_mul,←blockDiagonal_mul]
    unfold uniformLift
    congr 1
    funext q
    conv_lhs => rw [hWform]
    rw [Matrix.mul_smul,Matrix.smul_mul]
    rfl
  let s : Fin (Fintype.card (ι × Fin 3)) → ℝ :=
    fun i => h.eigenvalues₀ ((orderedSlots (ι := ι)) i).1/3
  let ew : Fin (Fintype.card ι) ≃ ι := Fintype.equivOfCardEq (Fintype.card_fin _)
  let slots := (orderedSlots (ι := ι)).trans (ew.prodCongr (Equiv.refl (Fin 3)))
  let d : ι × Fin 3 → ℝ := fun i => h.eigenvalues₀ (ew.symm i.1)/3
  have hD : D = diagonal (fun i => (d i : ℂ)) := by
    ext ⟨i,q⟩ ⟨j,r⟩
    by_cases hi : i=j <;> by_cases hq : q=r <;>
      simp [D,Matrix.blockDiagonal_apply,rd,
        Matrix.IsHermitian.eigenvalues,ew,d,hi,hq,Prod.ext_iff]; ring
  have hP : (uniformLift W).charpoly = D.charpoly := by
    rw [hEq,Matrix.charpoly_mul_comm,←mul_assoc,hK,one_mul]
  have hRoots₀ : (uniformLift W).charpoly.roots =
      Multiset.map (fun i => (d i : ℂ)) Finset.univ.val := by
    rw [hP,hD,Matrix.charpoly_diagonal,Polynomial.roots_prod]
    · simp
    · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  have hroots : ((uniformLift W).charpoly.roots.map Complex.re) =
      Multiset.map s Finset.univ.val := by
    rw [hRoots₀,Multiset.map_map]
    have hV := congrArg Finset.val (Finset.map_univ_equiv slots)
    change Multiset.map slots.toEmbedding Finset.univ.val = Finset.univ.val at hV
    rw [← hV,Multiset.map_map]
    congr 1
    funext i
    simp [slots,d,s,Function.comp_def]
  have hS : Antitone s := fun i j hij =>
    div_le_div_of_nonneg_right (h.eigenvalues₀_antitone (orderedSlots_first_monotone hij)) (by norm_num)
  suffices List.ofFn (uniformLift_pd hW).isHermitian.eigenvalues₀ = List.ofFn s from
    List.ofFn_inj.mp this
  rw [← (uniformLift_pd hW).isHermitian.sort_roots_charpoly_eq_eigenvalues₀]
  change ((uniformLift W).charpoly.roots.map Complex.re).sort (· ≥ ·) = _
  rw [hroots]
  simp only [Fin.univ_val_map, Multiset.coe_sort]
  apply List.mergeSort_of_pairwise
  simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]
  exact hS.sortedGE_ofFn

#print axioms uniformLift_spectrum_sorted
end PlatypusV2.M4UniformSpectrum

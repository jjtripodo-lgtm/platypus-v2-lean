module
public import PlatypusV2.TriangleMatrixEntropy
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

@[expose] public section

open Matrix BigOperators
open scoped ComplexOrder
namespace PlatypusV2.M4SpectralEntropy
open TriangleMatrixEntropy
variable {X : Type*} [Fintype X] [DecidableEq X]

theorem entropy_le_diagonal (M : Matrix X X ℂ) (hM : M.PosSemidef) :
    entropy M hM ≤ ∑ i, Real.negMulLog (M i i).re := by
  have he i : (M i i).re = ∑ j, weight hM.1.eigenvectorUnitary i j * hM.1.eigenvalues j := by
    conv_lhs => rw [hM.1.spectral_theorem]
    exact diagonal_of_conjugate _ _ _
  simp_rw [he]
  exact TriangleSpectralJensen.bistochastic_negMulLog
    (weight hM.1.eigenvectorUnitary) hM.1.eigenvalues (weight_nonneg _)
    (weight_row _) (weight_col _) hM.eigenvalues_nonneg

theorem entropy_of_diagonalization {M : Matrix X X ℂ} (hM : M.PosSemidef)
    (U : unitary (Matrix X X ℂ)) (d : X → ℝ)
    (hU : Unitary.conjStarAlgAut ℂ _ U M = diagonal (fun i => (d i : ℂ))) :
    entropy M hM = ∑ i, Real.negMulLog (d i) := by
  classical
  have hc : (Unitary.conjStarAlgAut ℂ _ U M).charpoly = M.charpoly := by
    rw [Unitary.conjStarAlgAut_apply, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc,
      Unitary.coe_star_mul_self, Matrix.one_mul]
  have hr : M.charpoly.roots = Multiset.map (fun i => (d i : ℂ)) Finset.univ.val := by
    rw [← hc, hU, Matrix.charpoly_diagonal, Polynomial.roots_prod]
    · simp
    · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  have hs := congrArg
    (fun s : Multiset ℂ => (s.map (fun z => Real.negMulLog z.re)).sum)
    (hM.1.roots_charpoly_eq_eigenvalues.symm.trans hr)
  simpa only [entropy, Finset.sum, Multiset.map_map, Function.comp_def, Complex.ofReal_re] using! hs

theorem entropy_diagonal (d : X → ℝ)
    (h : (diagonal (fun i => (d i : ℂ))).PosSemidef) :
    entropy _ h = ∑ i, Real.negMulLog (d i) := by
  apply entropy_of_diagonalization h 1 d
  simp

theorem entropy_scalar_add (C : Matrix X X ℂ) (hC : C.PosSemidef) (t : ℝ)
    (hT : ((t : ℂ) • (1 : Matrix X X ℂ) + C).PosSemidef) :
    entropy _ hT = ∑ i, Real.negMulLog (t + hC.1.eigenvalues i) := by
  apply entropy_of_diagonalization hT (star hC.1.eigenvectorUnitary)
  rw [map_add, map_smul, map_one, hC.1.conjStarAlgAut_star_eigenvectorUnitary]
  ext i j
  by_cases h : i = j
  · subst j
    simp [Matrix.smul_apply]
  · simp [Matrix.smul_apply, h]

theorem shifted_qutrit_entropy_lower (t m : ℝ) (ht : 0 ≤ t) (hm : 0 ≤ m)
    (d : Fin 3 → ℝ) (hd : ∀ i, 0 ≤ d i) (hdm : ∑ i, d i = m) :
    Real.negMulLog (t+m) + 2 * Real.negMulLog t ≤
      ∑ i, Real.negMulLog (t+d i) := by
  rcases hm.eq_or_lt with h | h
  · have hz i : d i = 0 := by
      have hi := Finset.single_le_sum (f := d) (fun j _ => hd j) (Finset.mem_univ i)
      linarith [hd i]
    simp_rw [hz, ← h, add_zero]
    simp
    linarith
  · let w : Fin 3 → ℝ := fun i => d i/m
    have hw i : 0 ≤ w i := div_nonneg (hd i) h.le
    have hws : (∑ i, w i) = 1 := by
      simp only [w, ← Finset.sum_div, hdm, div_self h.ne']
    have hwl i : w i ≤ 1 := by
      exact (Finset.single_le_sum (f := w) (fun j _ => hw j) (Finset.mem_univ i)).trans_eq hws
    have haw i : w i * (t+m)+(1-w i)*t = t+d i := by
      dsimp [w]
      field_simp [h.ne']
      ring
    have hc i : w i * Real.negMulLog (t+m) + (1-w i)*Real.negMulLog t ≤
        Real.negMulLog (t+d i) := by
      have hop := Real.concaveOn_negMulLog.2
        (show t+m ∈ Set.Ici 0 from add_nonneg ht hm) (show t ∈ Set.Ici 0 from ht)
        (hw i) (sub_nonneg.mpr (hwl i)) (show w i+(1-w i)=1 by ring)
      simpa only [smul_eq_mul, haw] using hop
    have hh := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hc i)
    simp only [Finset.sum_add_distrib, ←Finset.sum_mul, Finset.sum_sub_distrib,
      hws, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hh
    norm_num at hh
    linarith

#print axioms entropy_le_diagonal
#print axioms entropy_of_diagonalization
#print axioms entropy_diagonal
#print axioms entropy_scalar_add
#print axioms shifted_qutrit_entropy_lower
end PlatypusV2.M4SpectralEntropy

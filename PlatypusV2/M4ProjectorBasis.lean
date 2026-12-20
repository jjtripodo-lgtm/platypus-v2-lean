module
public import PlatypusV2.M4PhysicalConditionals
public import PlatypusTraceExpVariational
public import PlatypusUnitaryEntropy

@[expose] public section
namespace PlatypusV2.M4ProjectorBasis
open Matrix PlatypusV2.M4PhysicalConditionals PlatypusMatrixLogWeights
open PlatypusSpectralEffects PlatypusUnitaryEntropy PlatypusDiagonalFunctional PlatypusSpectralComposition

theorem projector_eigenvalues_zero_one (v : Bloch) (hv : ‖v‖ = 1) :
    let e := (projector_hermitian v).eigenvalues
    (e 0 = 0 ∧ e 1 = 1) ∨ (e 0 = 1 ∧ e 1 = 0) := by
  dsimp only
  let hH := projector_hermitian v
  let U : Matrix (Fin 2) (Fin 2) ℂ := hH.eigenvectorUnitary
  let D := rd hH.eigenvalues
  have hu : Uᴴ * U = 1 := star_left hH
  have hu' : U * Uᴴ = 1 := star_right hH
  have hA : projector v = U * D * Uᴴ := by
    rw [← spectralMatrix_id hH]
    exact form_eq hH id
  have hD : D * D = D := by
    have hh := projector_sq v hv
    have hc : Uᴴ * projector v * U = D := by
      rw [hA]
      simp only [← mul_assoc]
      calc
        Uᴴ * U * D * Uᴴ * U = D * (Uᴴ * U) := by simp [hu,mul_assoc]
        _ = D := by rw [hu,mul_one]
    rw [← hc]
    calc
      Uᴴ * projector v * U * (Uᴴ * projector v * U) =
          Uᴴ * (projector v * projector v) * U := by
            simp only [mul_assoc]
            rw [← mul_assoc U Uᴴ, hu',one_mul]
      _ = _ := by rw [hh]
  have h01 (i : Fin 2) : hH.eigenvalues i = 0 ∨ hH.eigenvalues i = 1 := by
    have h := congrFun (congrFun hD i) i
    simp only [D,rd,diagonal_mul_diagonal,diagonal_apply_eq] at h
    have hr := congrArg Complex.re h
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero] at hr
    rcases mul_eq_zero.mp (show hH.eigenvalues i * (hH.eigenvalues i - 1) = 0 by linarith)
      with h | h
    · exact Or.inl h
    · exact Or.inr (sub_eq_zero.mp h)
  have ht := congrArg Complex.re (hH.trace_eq_sum_eigenvalues.symm.trans (projector_trace v))
  simp [Fin.sum_univ_two] at ht
  change _ + _ = 1 at ht
  rcases h01 0 with hh|hh <;> rcases h01 1 with hk|hk
  · linarith
  · exact Or.inl ⟨hh,hk⟩
  · exact Or.inr ⟨hh,hk⟩
  · linarith

theorem projector_unitary_columns (v : Bloch) (hv : ‖v‖ = 1) :
    ∃ (U : Matrix (Fin 2) (Fin 2) ℂ) (b c : Fin 2), b ≠ c ∧ Uᴴ * U = 1 ∧
      (∀ i j, projector v i j = U i b * star (U j b)) ∧
      (∀ i j, projector (-v) i j = U i c * star (U j c)) := by
  let h := projector_hermitian v
  let U : Matrix (Fin 2) (Fin 2) ℂ := h.eigenvectorUnitary
  have hA : projector v = U * rd h.eigenvalues * Uᴴ := by
    exact (spectralMatrix_id h).symm.trans (form_eq h id)
  have hEntry (i j : Fin 2) : projector v i j =
      U i 0 * (h.eigenvalues 0 : ℂ) * star (U j 0) +
      U i 1 * (h.eigenvalues 1 : ℂ) * star (U j 1) := by
    conv_lhs => rw [hA]
    simp [Matrix.mul_apply, Fin.sum_univ_two, rd]
  have hId (i j : Fin 2) : (1 : Matrix (Fin 2) (Fin 2) ℂ) i j =
      U i 0 * star (U j 0) + U i 1 * star (U j 1) := by
    have hg := star_right h
    change U * Uᴴ = 1 at hg
    rw [← hg]
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  rcases projector_eigenvalues_zero_one v hv with ⟨h0,h1⟩ | ⟨h0,h1⟩
  · change h.eigenvalues 0 = 0 at h0
    change h.eigenvalues 1 = 1 at h1
    refine ⟨U,1,0,by decide,star_left h,?_,?_⟩
    · intro i j
      simp [hEntry,h0,h1]
    · intro i j
      rw [projector_antipodal, Matrix.sub_apply, hId,hEntry]
      simp [h0,h1]
  · change h.eigenvalues 0 = 1 at h0
    change h.eigenvalues 1 = 0 at h1
    refine ⟨U,0,1,by decide,star_left h,?_,?_⟩
    · intro i j
      simp [hEntry,h0,h1]
    · intro i j
      rw [projector_antipodal, Matrix.sub_apply, hId,hEntry]
      simp [h0,h1]

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

noncomputable def basisEmbed (U : Matrix (Fin 2) (Fin 2) ℂ) (b : Fin 2) :
    Matrix (κ × Fin 2) κ ℂ :=
  fun i j => if i.1 = j then U i.2 b else 0

theorem conditional_eq_basis_compression
    (ρ : Matrix (κ × Fin 2) (κ × Fin 2) ℂ)
    (v : Bloch) {U : Matrix (Fin 2) (Fin 2) ℂ} (hU : Uᴴ * U = 1) (b : Fin 2)
    (hP : ∀ i j, projector v i j = U i b * star (U j b)) :
    conditional ρ v = (2 : ℂ) • ((basisEmbed U b)ᴴ * ρ * basisEmbed U b) := by
  have he (j : Fin 2) : embedColumn (κ := κ) v j = star (U j b) • basisEmbed U b := by
    ext ⟨i,a⟩ k
    by_cases hi : i = k <;> simp [embedColumn,basisEmbed,hi,hP,mul_comm]
  have hcoef : star (U 0 b) * U 0 b + star (U 1 b) * U 1 b = 1 := by
    have h := congrFun (congrFun hU b) b
    simpa [Matrix.mul_apply, Fin.sum_univ_two, mul_comm] using h
  unfold conditional
  dsimp only
  rw [he 0,he 1]
  simp only [Matrix.conjTranspose_smul,star_star,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
    ← add_smul,hcoef,one_smul,two_smul]

#print axioms conditional_eq_basis_compression
#print axioms projector_unitary_columns
#print axioms projector_eigenvalues_zero_one
end PlatypusV2.M4ProjectorBasis

module
public import PlatypusSurvivingBlocks
public import Mathlib.Algebra.BigOperators.Module
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

namespace PlatypusV2.M4TraceRearrangement
open Finset
theorem prefix_capacity {n k : ℕ} (hk : k ≤ n)
    (b c : ℕ → ℝ) (hb : AntitoneOn b {i | i < n})
    (hc : ∀ j < n, c j ∈ Set.Icc (0:ℝ) 1) (hC : ∑ j ∈ range n, c j = k) :
    (∑ j ∈ range n, c j * b j) ≤ ∑ j ∈ range k, b j := by
  classical
  rcases lt_or_eq_of_le hk with hkn | rfl
  · have hFilter : (range n).filter (· < k) = range k := by
      ext j
      simp only [mem_filter,mem_range]
      omega
    have h := sum_le_sum (s := range n) (fun j hj => by
      have hjn := mem_range.mp hj
      by_cases h : j < k
      · have hbk : b k ≤ b j := hb hjn hkn h.le
        exact (show c j * (b j-b k) ≤ (if j<k then b j-b k else 0) from by
          rw [ite_eq_left h]
          exact mul_le_of_le_one_left (sub_nonneg.mpr hbk) (hc j hjn).2)
      · have hbk : b j ≤ b k := hb hkn hjn (by omega)
        exact (show c j * (b j-b k) ≤ (if j<k then b j-b k else 0) from by
          rw [ite_eq_right h]
          exact mul_nonpos_of_nonneg_of_nonpos (hc j hjn).1 (sub_nonpos.mpr hbk)))
    rw [← sum_filter,hFilter] at h
    simp only [mul_sub,sum_sub_distrib,← sum_mul,hC,sum_const,card_range,nsmul_eq_mul] at h
    linarith
  · have hp : ∀ j < k, c j = 1 := by
      have he : (∑ j ∈ range k, (1-c j)) = 0 := by
        simp [sum_sub_distrib,hC]
      intro j hj
      have hh := single_le_sum (f := fun x => 1-c x)
        (s := range k) (fun i hi => sub_nonneg.mpr (hc i (mem_range.mp hi)).2) (mem_range.mpr hj)
      rw [he] at hh
      linarith [(hc j hj).2]
    exact le_of_eq (sum_congr rfl (fun j hj => by rw [hp j (mem_range.mp hj),one_mul]))

theorem ordered_weight_dotProduct {n : ℕ} (a B b : ℕ → ℝ)
    (ha : AntitoneOn a {i | i<n})
    (hp : ∀ k ≤ n, (∑ i ∈ range k, B i) ≤ ∑ i ∈ range k, b i)
    (ht : (∑ i ∈ range n, B i) = ∑ i ∈ range n, b i) :
    (∑ i ∈ range n, a i * B i) ≤ ∑ i ∈ range n, a i * b i := by
  simpa only [smul_eq_mul] using (show (∑ i ∈ range n, a i • B i) ≤
      ∑ i ∈ range n, a i • b i from by
    rw [sum_range_by_parts a B, sum_range_by_parts a b,ht]
    apply sub_le_sub_left
    apply sum_le_sum
    intro i hi
    have hi' := mem_range.mp hi
    have hi0 : i<n := by omega
    have hi1 : i+1<n := by omega
    have hneg : a (i+1)-a i ≤ 0 := sub_nonpos.mpr (ha hi0 hi1 (by omega))
    exact mul_le_mul_of_nonpos_left (hp (i+1) (by omega)) hneg)

theorem doubly_stochastic_rearrangement {n : ℕ} (a b : ℕ → ℝ) (w : ℕ → ℕ → ℝ)
    (ha : AntitoneOn a {i | i<n}) (hb : AntitoneOn b {i | i<n})
    (hw : ∀ i<n, ∀ j<n, 0 ≤ w i j)
    (hr : ∀ i<n, ∑ j ∈ range n, w i j = 1)
    (hc : ∀ j<n, ∑ i ∈ range n, w i j = 1) :
    (∑ i ∈ range n, ∑ j ∈ range n, a i * w i j * b j) ≤
      ∑ i ∈ range n, a i * b i := by
  let B := fun i => ∑ j ∈ range n, w i j * b j
  have he (k : ℕ) : (∑ i ∈ range k, B i) =
      ∑ j ∈ range n, (∑ i ∈ range k, w i j) * b j := by
    unfold B
    rw [sum_comm]
    simp only [sum_mul]
  have ht : (∑ i ∈ range n, B i) = ∑ i ∈ range n, b i := by
    rw [he]
    exact sum_congr rfl (fun j hj => by rw [hc j (mem_range.mp hj),one_mul])
  have hp (k : ℕ) (hk : k ≤ n) : (∑ i ∈ range k, B i) ≤ ∑ i ∈ range k, b i := by
    rw [he]
    apply prefix_capacity hk b _ hb
    · intro j hj
      refine ⟨sum_nonneg (fun i hi => hw i ((mem_range.mp hi).trans_le hk) j hj),?_⟩
      rw [← hc j hj]
      exact sum_le_sum_of_subset_of_nonneg (range_mono hk)
        (fun i hi _ => hw i (mem_range.mp hi) j hj)
    · rw [sum_comm]
      calc
        (∑ i ∈ range k, ∑ j ∈ range n, w i j) = ∑ _ ∈ range k, (1:ℝ) :=
          sum_congr rfl (fun i hi => hr i ((mem_range.mp hi).trans_le hk))
        _ = k := by simp
  have h := ordered_weight_dotProduct a B b ha hp ht
  unfold B at h
  simp only [mul_sum,mul_assoc] at h ⊢
  exact h

theorem finite_rearrangement {n : ℕ} (a b : Fin n → ℝ) (w : Fin n → Fin n → ℝ)
    (ha : Antitone a) (hb : Antitone b)
    (hw : ∀ i j, 0 ≤ w i j) (hr : ∀ i, ∑ j, w i j = 1)
    (hc : ∀ j, ∑ i, w i j = 1) :
    (∑ i, ∑ j, a i*w i j*b j) ≤ ∑ i, a i*b i := by
  let ae (i : ℕ) := if h : i<n then a ⟨i,h⟩ else 0
  let be (i : ℕ) := if h : i<n then b ⟨i,h⟩ else 0
  let we (i j : ℕ) := if h : i<n then if h' : j<n then w ⟨i,h⟩ ⟨j,h'⟩ else 0 else 0
  have hAe : AntitoneOn ae {i | i<n} := by
    intro i hi j hj hij
    change i<n at hi
    change j<n at hj
    simpa only [ae,dite_eq_left hi,dite_eq_left hj] using ha (show (⟨i,hi⟩ : Fin n) ≤ ⟨j,hj⟩ from hij)
  have hBe : AntitoneOn be {i | i<n} := by
    intro i hi j hj hij
    change i<n at hi
    change j<n at hj
    simpa only [be,dite_eq_left hi,dite_eq_left hj] using hb (show (⟨i,hi⟩ : Fin n) ≤ ⟨j,hj⟩ from hij)
  have hWe (i : ℕ) (hi : i<n) (j : ℕ) (hj : j<n) : 0 ≤ we i j := by
    simpa only [we,dite_eq_left hi,dite_eq_left hj] using hw ⟨i,hi⟩ ⟨j,hj⟩
  have hR (i : ℕ) (hi : i<n) : ∑ j ∈ range n, we i j = 1 := by
    rw [Finset.sum_range]
    simpa [we,hi] using hr ⟨i,hi⟩
  have hC (j : ℕ) (hj : j<n) : ∑ i ∈ range n, we i j = 1 := by
    rw [Finset.sum_range]
    simpa [we,hj] using hc ⟨j,hj⟩
  have h := doubly_stochastic_rearrangement ae be we hAe hBe hWe hR hC
  rw [Finset.sum_range,Finset.sum_range] at h
  simp_rw [Finset.sum_range] at h
  simpa [ae,be,we] using h

open Matrix
theorem unitary_diagonal_trace_rearrangement {n : ℕ} (a b : Fin n → ℝ) (ha : Antitone a)
    (hb : Antitone b) (U : Matrix (Fin n) (Fin n) ℂ) (hu : Uᴴ*U=1) :
    (diagonal (fun i => (a i : ℂ)) * (U * diagonal (fun i => (b i : ℂ)) * Uᴴ)).trace.re ≤
      ∑ i, a i*b i := by
  have hu' := mul_eq_one_comm.mp hu
  let w := fun i j => Complex.normSq (U i j)
  have hw (i j : Fin n) : 0 ≤ w i j := Complex.normSq_nonneg _
  have hr (i : Fin n) : ∑ j, w i j = 1 := by
    have h := congrArg Complex.re (congrFun (congrFun hu' i) i)
    simpa [Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.star_def,Complex.mul_conj,w] using h
  have hc (j : Fin n) : ∑ i, w i j = 1 := by
    have h := congrArg Complex.re (congrFun (congrFun hu j) j)
    have he (i : Fin n) : star (U i j) * U i j = (w i j : ℂ) := by
      rw [mul_comm]
      exact Complex.mul_conj _
    simpa [Matrix.mul_apply,Matrix.conjTranspose_apply,w,Complex.normSq_apply] using h
  have ht : (diagonal (fun i => (a i : ℂ)) *
      (U * diagonal (fun i => (b i : ℂ)) * Uᴴ)).trace.re =
        ∑ i, ∑ j, a i*w i j*b j := by
    simp only [Matrix.trace,Matrix.diag,Matrix.diagonal_mul,Complex.re_sum]
    apply sum_congr rfl
    intro i _
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal,Matrix.conjTranspose_apply,Finset.mul_sum,Complex.re_sum]
    apply sum_congr rfl
    intro j _
    rw [show (a i : ℂ) * (U i j * (b j : ℂ) * star (U i j)) =
      (a i : ℂ) * (U i j * star (U i j)) * (b j : ℂ) by ring]
    rw [show U i j * star (U i j) = (w i j : ℂ) from Complex.mul_conj _]
    simp
  rw [ht]
  exact finite_rearrangement a b w ha hb hw hr hc

open PlatypusMatrixLogWeights PlatypusSpectralComposition PlatypusDiagonalFunctional
open PlatypusUnitaryEntropy

theorem hermitian_trace_rearrangement {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A C : Matrix ι ι ℂ} (hA : A.IsHermitian) (hC : C.IsHermitian)
    (f : ℝ → ℝ) (hf : MonotoneOn f (Set.range hC.eigenvalues₀)) :
    (A * spectralMatrix hC f).trace.re ≤
      ∑ i, hA.eigenvalues₀ i * f (hC.eigenvalues₀ i) := by
  let U : Matrix ι ι ℂ := hA.eigenvectorUnitary
  let W : Matrix ι ι ℂ := hC.eigenvectorUnitary
  let V := Uᴴ * W
  let D := rd hA.eigenvalues
  let E := rd (fun i => f (hC.eigenvalues i))
  have hU : Uᴴ * U = 1 := star_left hA
  have hU' : U * Uᴴ = 1 := star_right hA
  have hW : Wᴴ * W = 1 := star_left hC
  have hV : Vᴴ * V = 1 := by
    unfold V
    rw [conjTranspose_mul,conjTranspose_conjTranspose]
    calc
      Wᴴ * U * (Uᴴ * W) = Wᴴ * (U * Uᴴ) * W := by simp only [mul_assoc]
      _ = 1 := by rw [hU',mul_one,hW]
  have hAform : A = U*D*Uᴴ := (spectralMatrix_id hA).symm.trans (form_eq hA id)
  have hCform : spectralMatrix hC f = W*E*Wᴴ := form_eq hC f
  have hprod : A * spectralMatrix hC f = U * (D * (V * E * Vᴴ)) * Uᴴ := by
    rw [hAform,hCform]
    unfold V
    rw [conjTranspose_mul,conjTranspose_conjTranspose]
    calc
      U * D * Uᴴ * (W * E * Wᴴ) = U * (D * ((Uᴴ*W)*E*Wᴴ)) :=
        by simp only [mul_assoc]
      _ = U * (D * ((Uᴴ*W)*E*Wᴴ)) * (U * Uᴴ) := by rw [hU',mul_one]
      _ = _ := by simp only [mul_assoc]
  let e : Fin (Fintype.card ι) ≃ ι := Fintype.equivOfCardEq (Fintype.card_fin _)
  let X := V.submatrix e e
  have hX : Xᴴ * X = 1 := by
    change Vᴴ.submatrix e e * V.submatrix e e = 1
    rw [submatrix_mul_equiv,hV,submatrix_one_equiv]
  have ha : D.submatrix e e = diagonal (fun i => (hA.eigenvalues₀ i : ℂ)) := by
    rw [show D = diagonal (fun i => (hA.eigenvalues i : ℂ)) by rfl,
      submatrix_diagonal_equiv]
    congr 1
    funext i
    simp [Matrix.IsHermitian.eigenvalues,e]
  have hb : E.submatrix e e = diagonal (fun i => (f (hC.eigenvalues₀ i) : ℂ)) := by
    rw [show E = diagonal (fun i => (f (hC.eigenvalues i) : ℂ)) by rfl,
      submatrix_diagonal_equiv]
    congr 1
    funext i
    simp [Matrix.IsHermitian.eigenvalues,e]
  have hsmall := unitary_diagonal_trace_rearrangement hA.eigenvalues₀
    (fun i => f (hC.eigenvalues₀ i)) hA.eigenvalues₀_antitone
    (fun i j hij => hf ⟨j,rfl⟩ ⟨i,rfl⟩ (hC.eigenvalues₀_antitone hij)) X hX
  rw [hprod,trace_conjugation _ _ hU]
  have hSub : (D * (V * E * Vᴴ)).submatrix e e =
      D.submatrix e e * (X * E.submatrix e e * Xᴴ) := by
    change _ = _ * (V.submatrix e e * _ * Vᴴ.submatrix e e)
    rw [submatrix_mul_equiv,submatrix_mul_equiv,submatrix_mul_equiv]
  have htr : ((D * (V * E * Vᴴ)).submatrix e e).trace = (D * (V * E * Vᴴ)).trace :=
    e.sum_comp (fun i => (D * (V * E * Vᴴ)) i i)
  rw [← htr,hSub,ha,hb]
  exact hsmall

#print axioms hermitian_trace_rearrangement
#print axioms unitary_diagonal_trace_rearrangement
#print axioms doubly_stochastic_rearrangement
end PlatypusV2.M4TraceRearrangement

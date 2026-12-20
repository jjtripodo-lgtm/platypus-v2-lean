module
public import PlatypusV2.M4GroupedSpectrum
public import PlatypusGibbsDensity

@[expose] public section

namespace PlatypusV2.M4GibbsScalar
open Finset Matrix PlatypusTraceExpVariational PlatypusMatrixLogWeights PlatypusGibbsDensity
open PlatypusV2.M4GroupedSpectrum
open scoped ComplexOrder
variable {J : Type*} [Fintype J]

theorem scalar_gibbs_bound [Nonempty J] (w h : J → ℝ)
    (hw : ∀ j, 0 < w j) (ht : ∑ j, w j = 1) :
    (∑ j, w j * h j) + ∑ j, Real.negMulLog (w j) ≤ Real.log (∑ j, Real.exp (h j)) := by
  let Z := ∑ j, Real.exp (h j)
  have hZ : 0 < Z := sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty
  let p j := Real.exp (h j)/Z
  have hp (j : J) : 0 < p j := div_pos (Real.exp_pos _) hZ
  have hP : ∑ j, p j = 1 := by
    simp only [p,div_eq_mul_inv,← sum_mul]
    exact mul_inv_cancel₀ hZ.ne'
  have hterm (j : J) : w j * (h j - Real.log Z - Real.log (w j)) ≤ p j-w j := by
    have hh0 := Real.log_le_sub_one_of_pos (div_pos (hp j) (hw j))
    rw [Real.log_div (hp j).ne' (hw j).ne'] at hh0
    change Real.log (Real.exp (h j)/Z) - Real.log (w j) ≤ _ at hh0
    rw [Real.log_div (Real.exp_pos _).ne' hZ.ne',Real.log_exp] at hh0
    have hh := mul_le_mul_of_nonneg_left hh0 (hw j).le
    calc
      _ ≤ w j * (p j / w j-1) := hh
      _ = _ := by field_simp [(hw j).ne']
  have hsum := sum_le_sum (s := univ) (fun j _ => hterm j)
  simp only [mul_sub,sum_sub_distrib,← sum_mul,ht,hP,one_mul,sub_self] at hsum
  unfold Real.negMulLog
  simp only [neg_mul,sum_neg_distrib]
  change _ ≤ Real.log Z
  linarith

theorem triple_geometric_log {a b c : ℝ} (ha : 0<a) (hb : 0<b) (hc : 0<c) :
    Real.exp ((Real.log a+Real.log b+Real.log c)/3) = normalizedBead a b c := by
  unfold normalizedBead
  rw [Real.rpow_def_of_pos (by positivity), Real.log_mul (mul_ne_zero ha.ne' hb.ne') hc.ne',
    Real.log_mul ha.ne' hb.ne']
  ring

theorem sorted_matEntropy {A : Matrix J J ℂ} [DecidableEq J] (hA : A.IsHermitian) :
    matEntropy hA = ∑ i, Real.negMulLog (hA.eigenvalues₀ i) := by
  unfold matEntropy
  rw [trace_spectralMatrix]
  simp only [spectralWeight_self_eq,Real.negMulLog,neg_mul,← sum_neg_distrib]
  let e : Fin (Fintype.card J) ≃ J := Fintype.equivOfCardEq (Fintype.card_fin _)
  rw [← e.sum_comp (fun i => -(Real.log (hA.eigenvalues i)*hA.eigenvalues i))]
  apply sum_congr rfl
  intro i _
  simp [Matrix.IsHermitian.eigenvalues,e,mul_comm]

theorem sorted_mass {A : Matrix J J ℂ} [DecidableEq J] (hA : A.IsHermitian)
    (ht : A.trace = 1) : ∑ i, hA.eigenvalues₀ i = 1 := by
  have h := congrArg Complex.re (hA.trace_eq_sum_eigenvalues.symm.trans ht)
  simp only [Complex.re_sum,Complex.one_re] at h
  change ∑ i, hA.eigenvalues i = 1 at h
  let e : Fin (Fintype.card J) ≃ J := Fintype.equivOfCardEq (Fintype.card_fin _)
  rw [← e.sum_comp hA.eigenvalues] at h
  simpa [Matrix.IsHermitian.eigenvalues,e] using h

theorem sorted_pos {A : Matrix J J ℂ} [DecidableEq J] (hA : A.PosDef) (i : Fin (Fintype.card J)) :
    0 < hA.isHermitian.eigenvalues₀ i := by
  let e : Fin (Fintype.card J) ≃ J := Fintype.equivOfCardEq (Fintype.card_fin _)
  simpa [Matrix.IsHermitian.eigenvalues,e] using hA.eigenvalues_pos (e i)

#print axioms scalar_gibbs_bound
#print axioms sorted_matEntropy
end PlatypusV2.M4GibbsScalar

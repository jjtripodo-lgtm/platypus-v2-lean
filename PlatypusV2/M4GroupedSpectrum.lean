module
public import PlatypusV2.M4TripleEntropy
public import PlatypusV2.M4ProfileMixing
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

namespace PlatypusV2.M4GroupedSpectrum
open Finset PlatypusV2.M4QutritProfile
open PlatypusV2.M4TripleEntropy PlatypusV2.M4ReferenceSlope PlatypusV2.M4ReferenceMixing
open PlatypusV2.M4ProfileMixing
variable {J : Type*} [Fintype J]

noncomputable def mass (lams : J → Fin 3 → ℝ) (j : J) : ℝ := ∑ q, lams j q
noncomputable def component (lams : J → Fin 3 → ℝ) (j : J) (q : Fin 3) : ℝ := lams j q / mass lams j
noncomputable def normalizedBead (a b c : ℝ) : ℝ := (a*b*c)^(1/3:ℝ)

theorem normalizedBead_cube {a b c : ℝ} (h : 0 ≤ a*b*c) :
    normalizedBead a b c ^ 3 = a*b*c := by
  simpa only [normalizedBead,one_div,Nat.cast_ofNat] using
    Real.rpow_inv_natCast_pow h (show (3:ℕ) ≠ 0 by decide)

theorem normalizedBead_entropy {a b c : ℝ} (hc : 0<c) (hcb : c≤b) (hba : b≤a)
    (hsum : a+b+c=1) :
    normalizedBead a b c ∈ Set.Ioc (0:ℝ) (1/3) ∧
    fQ (normalizedBead a b c) ≤ Real.negMulLog a + Real.negMulLog b + Real.negMulLog c := by
  obtain ⟨x,hx,hp,he⟩ := fixed_product_entropy_min hc hcb hba hsum
  have ha : 0<a := by linarith
  have hb : 0<b := by linarith
  have hu : 0 < normalizedBead a b c := by unfold normalizedBead; positivity
  have hcube := normalizedBead_cube (by positivity : (0:ℝ) ≤ a*b*c)
  have hmax : a*b*c ≤ 1/27 := by
    rw [← hp]
    have h := cubeBead_strictAnti.antitoneOn (show (1/3:ℝ) ∈ Set.Icc (1/3) 1 by norm_num) hx hx.1
    norm_num [cubeBead] at h
    exact h
  have hle : normalizedBead a b c ≤ 1/3 := by
    by_contra! hbad
    have hlt := pow_lt_pow_left₀ hbad (by norm_num : (0:ℝ) ≤ 1/3) (by decide : (3:ℕ) ≠ 0)
    rw [hcube] at hlt
    nlinarith
  exact ⟨⟨hu,hle⟩,(fQ_physical_profile ⟨hu.le,hle⟩ hx (hp.trans hcube.symm)).symm ▸ he⟩

theorem grouped_spectrum_entropy (lams : J → Fin 3 → ℝ)
    (hlams : ∀ j q, 0 < lams j q) (hdec : ∀ j, Antitone (lams j))
    (ht : ∑ j, ∑ q, lams j q = 1) :
    fQ (∑ j, normalizedBead (lams j 0) (lams j 1) (lams j 2)) ≤
      ∑ j, ∑ q, Real.negMulLog (lams j q) := by
  classical
  let m := mass lams
  let p := component lams
  let g := fun j => normalizedBead (p j 0) (p j 1) (p j 2)
  let u := fun j => 3*g j
  have hm (j : J) : 0 < m j := sum_pos (fun q _ => hlams j q) univ_nonempty
  have hDec (j : J) : Antitone (p j) :=
    fun _ _ h => div_le_div_of_nonneg_right (hdec j h) (hm j).le
  have hPos (j : J) (q : Fin 3) : 0 < p j q := div_pos (hlams j q) (hm j)
  have hP (j : J) : p j 0 + p j 1 + p j 2 = 1 := by
    unfold p component
    rw [← add_div,← add_div,← Fin.sum_univ_three]
    exact div_self (hm j).ne'
  have hh (j : J) := normalizedBead_entropy (hPos j 2) (hDec j (by decide : (1:Fin 3) ≤ 2))
    (hDec j (by decide : (0:Fin 3) ≤ 1)) (hP j)
  have hU (j : J) : u j ∈ Set.Ioc (0:ℝ) 1 := by
    change 3*g j ∈ Set.Ioc (0:ℝ) 1
    exact ⟨by linarith [(hh j).1.1], by linarith [(hh j).1.2]⟩
  have hMe (j : J) : m j * g j = normalizedBead (lams j 0) (lams j 1) (lams j 2) := by
    have hL := normalizedBead_cube (a:=p j 0) (b:=p j 1) (c:=p j 2)
      (mul_nonneg (mul_nonneg (hPos j 0).le (hPos j 1).le) (hPos j 2).le)
    have hR := normalizedBead_cube (a:=lams j 0) (b:=lams j 1) (c:=lams j 2) (mul_nonneg (mul_nonneg (hlams j 0).le (hlams j 1).le) (hlams j 2).le)
    apply (pow_left_inj₀ (mul_nonneg (hm j).le (hh j).1.1.le)
      (show 0 ≤ normalizedBead (lams j 0) (lams j 1) (lams j 2) by unfold normalizedBead; exact Real.rpow_nonneg (mul_nonneg (mul_nonneg (hlams j 0).le (hlams j 1).le) (hlams j 2).le) _)
      (by decide : (3:ℕ) ≠ 0)).mp
    rw [mul_pow,show g j ^ 3 = p j 0*p j 1*p j 2 from hL,hR]
    change m j ^ 3 * ((lams j 0/m j)*(lams j 1/m j)*(lams j 2/m j)) = _
    field_simp [(hm j).ne']
  have hE (j : J) : (∑ q, Real.negMulLog (lams j q)) =
      -(m j * Real.log (m j)) + m j * (∑ q, Real.negMulLog (p j q)) := by
    have hmlams (q : Fin 3) : m j * p j q = lams j q := by
      change m j * (lams j q / m j) = _
      field_simp [(hm j).ne']
    have he (q : Fin 3) : Real.negMulLog (lams j q) =
        p j q * (-(m j * Real.log (m j))) + m j * Real.negMulLog (p j q) := by
      rw [← hmlams q]
      unfold Real.negMulLog
      rw [Real.log_mul (hm j).ne' (hPos j q).ne']
      ring
    simp only [he,sum_add_distrib,← sum_mul,← mul_sum,Fin.sum_univ_three,hP,one_mul]
  have hMix := normalized_qutrit_profile_mixing m u hm ht hU
  have hMu : (∑ j, m j*u j)/3 = ∑ j, normalizedBead (lams j 0) (lams j 1) (lams j 2) := by
    simp only [div_eq_mul_inv,Finset.sum_mul]
    exact sum_congr rfl (fun j _ => by rw [show m j*u j*3⁻¹=m j*g j by unfold u; ring,hMe])
  change fQ ((∑ j,m j*u j)/3) ≤ _ at hMix
  rw [hMu] at hMix
  refine hMix.trans ?_
  simp only [hE,mixingEntropy,sum_add_distrib]
  apply add_le_add_right
  apply sum_le_sum
  intro j _
  have hGu : profile (u j) = fQ (g j) := by
    unfold profile u
    rw [show 3*g j/3=g j by ring]
  rw [hGu,Fin.sum_univ_three]
  exact mul_le_mul_of_nonneg_left (hh j).2 (hm j).le

#print axioms grouped_spectrum_entropy
end PlatypusV2.M4GroupedSpectrum

module
public import PlatypusV2.PlaneCalibration
public import Mathlib.Tactic.Positivity

@[expose] public section

open Set BigOperators
namespace PlatypusV2.PlaneClosedWeight
open PlaneCalibration PlaneConcavity

theorem bead_le_one {b u : ℝ} (hb : b ∈ Icc 0 1) (hu : u ∈ Icc 0 1) :
    bead b u ≤ 1 := by
  have h₁ := Real.rpow_le_one hu.1 hu.2 hb.1
  have h₂ := Real.rpow_le_one (sub_nonneg.mpr hu.2) (by linarith [hu.1])
    (sub_nonneg.mpr hb.2)
  have hp : 0 ≤ (1-u)^(1-b) := Real.rpow_nonneg (sub_nonneg.mpr hu.2) _
  unfold bead
  exact (mul_le_mul_of_nonneg_right h₁ hp).trans (by simpa using h₂)

theorem bead_at_bias {b : ℝ} (hb : 1/2 ≤ b) (hb' : b ≤ 1) :
    bead b b = Real.exp (-Real.binEntropy b) := by
  rcases hb'.lt_or_eq with h | rfl
  · have hb0 : 0 < b := by linarith
    have hb1 : 0 < 1-b := sub_pos.mpr h
    unfold bead
    rw [Real.rpow_def_of_pos hb0,Real.rpow_def_of_pos hb1,←Real.exp_add]
    congr 1
    simp [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog_def]
    ring
  · simp [bead]

theorem bead_le_bias {b u : ℝ} (hb : 1/2 ≤ b) (hb' : b ≤ 1) (hu : u ∈ Icc b 1) :
    bead b u ≤ bead b b := by
  rcases hb'.lt_or_eq with h | rfl
  · have hb0 : 0 < b := by linarith
    have hb1 : 0 < 1-b := sub_pos.mpr h
    have hu0 := hb0.le.trans hu.1
    have hm := Real.geom_mean_le_arith_mean2_weighted hb0.le hb1.le
      (div_nonneg hu0 hb0.le) (div_nonneg (sub_nonneg.mpr hu.2) hb1.le) (by ring)
    rw [Real.div_rpow hu0 hb0.le,Real.div_rpow (sub_nonneg.mpr hu.2) hb1.le,div_mul_div_comm] at hm
    change bead b u / bead b b ≤ _ at hm
    have hp : 0 < bead b b := by unfold bead; positivity
    have hr : b*(u/b)+(1-b)*((1-u)/(1-b))=1 := by
      field_simp [hb0.ne',hb1.ne']
      ring
    rw [hr] at hm
    exact (div_le_one hp).mp hm
  · obtain rfl : u=1 := le_antisymm hu.2 hu.1
    exact le_rfl

/-- Endpoint-complete scalar envelope: an arbitrarily sharp positive clock
exists even for deterministic activity or a pure inside reset. -/
theorem epsilon_clock {b a eps : ℝ} (hb : 1/2 ≤ b) (hb' : b ≤ 1)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (he : 0 < eps) :
    ∃ d C : ℝ, 0 < d ∧ 0 < C ∧ (∀ u ∈ Icc b 1, u + d*bead b u ≤ C) ∧
      Real.log C + a*(Real.binEntropy b-Real.log d) ≤
        J (1-b) (Real.binEntropy b) a + eps := by
  have he1 : 1 < Real.exp eps := by simpa using Real.exp_lt_exp.mpr he
  have hde : 0 < Real.exp eps-1 := by linarith
  have hb0 : 0 ≤ b := by linarith
  rcases ha.eq_or_lt with h | h
  · subst a
    let d := Real.exp eps-1
    refine ⟨d,Real.exp eps,hde,Real.exp_pos _,?_,?_⟩
    · intro u hu
      have hs := mul_le_mul_of_nonneg_left (bead_le_one ⟨hb0,hb'⟩ ⟨hb0.trans hu.1,hu.2⟩) hde.le
      dsimp [d] at *
      linarith [hu.2]
    · simp [J,Real.log_exp]
  rcases ha'.lt_or_eq with h' | h'
  · rcases hb'.lt_or_eq with hl | rfl
    · obtain ⟨hd, hx, hmax⟩ := calibrated_clock_properties hb0 hl h h'
      let x := slot b a
      let d := clock b a
      have hx0 : 0 < x := lt_of_lt_of_le (by linarith) hx.1
      have hgb : 0 ≤ bead b x := by
        unfold bead
        exact mul_nonneg (Real.rpow_nonneg hx0.le _) (Real.rpow_nonneg (sub_nonneg.mpr hx.2) _)
      refine ⟨d,x+d*bead b x,hd,by positivity,hmax,?_⟩
      rw [calibrated_value hb0 hl h h']
      linarith
    · let d := a/(1-a)
      let C := 1+d
      have hd : 0 < d := div_pos h (sub_pos.mpr h')
      have hc : 0 < C := by dsimp [C]; positivity
      refine ⟨d,C,hd,hc,?_,?_⟩
      · intro u hu
        obtain rfl : u=1 := le_antisymm hu.2 hu.1
        simp [C,bead]
      · have hz : 1-a ≠ 0 := sub_ne_zero.mpr h'.ne'
        have hc' : C = 1/(1-a) := by dsimp [C,d]; field_simp; ring
        have hd' : Real.log d = Real.log a-Real.log (1-a) := Real.log_div h.ne' hz
        rw [hc',Real.log_div one_ne_zero hz,hd']
        simp [J, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog_def]
        linarith only [he, show -Real.log (1-a) + a * -(Real.log a - Real.log (1-a)) =
          a * -Real.log a + (1-a) * -Real.log (1-a) by ring]
  · subst a
    let B := bead b b
    have hB : 0 < B := by rw [show B=Real.exp (-Real.binEntropy b) from bead_at_bias hb hb']; positivity
    let d := (B*(Real.exp eps-1))⁻¹
    have hd : 0 < d := inv_pos.mpr (mul_pos hB hde)
    let C := 1+d*B
    have hC : 0 < C := by dsimp [C]; positivity
    refine ⟨d,C,hd,hC,?_,?_⟩
    · intro u hu
      have ht := mul_le_mul_of_nonneg_left (bead_le_bias hb hb' hu) hd.le
      dsimp [C,B] at *
      linarith [hu.2]
    · have hCd : C/d = B*Real.exp eps := by
        change (1+d*B)/d = _
        rw [add_div, mul_comm d B, mul_div_cancel_right₀ _ hd.ne']
        dsimp [d]
        simp only [one_div,inv_inv]
        ring
      have hlog : Real.log C-Real.log d = -Real.binEntropy b+eps := by
        rw [←Real.log_div hC.ne' hd.ne',hCd,Real.log_mul hB.ne' (Real.exp_pos _).ne',
          show B=Real.exp (-Real.binEntropy b) from bead_at_bias hb hb',
          Real.log_exp,Real.log_exp]
      rw [show J (1-b) (Real.binEntropy b) 1=0 by simp [J]]
      linarith only [hlog]

/-- The weighted qubit dual envelope implies the manuscript's sum of J
objectives at all deterministic occupancies and pure reset endpoints. The
supplied dual bound is the exact interface to the weighted tensor theorem. -/
theorem closed_weighted_qubit_application {I : Type*} [Fintype I]
    (b a : I → ℝ) (hb : ∀ i, b i ∈ Icc (1/2) 1) (ha : ∀ i, a i ∈ Icc 0 1)
    (Ic : ℝ)
    (hdual : ∀ d C : I → ℝ, (∀ i, 0 < d i) → (∀ i, 0 < C i) →
      (∀ i u, u ∈ Icc (b i) 1 → u+d i*bead (b i) u ≤ C i) →
      Ic ≤ ∑ i, (Real.log (C i)+a i*(Real.binEntropy (b i)-Real.log (d i)))) :
    Ic ≤ ∑ i, J (1-b i) (Real.binEntropy (b i)) (a i) := by
  refine le_of_forall_pos_le_add fun eps he => ?_
  let n : ℝ := Fintype.card I
  let f := eps/(n+1)
  have hn : 0 ≤ n := by positivity
  have hnp : 0 < n+1 := by positivity
  have hf : 0 < f := div_pos he hnp
  have hall i := epsilon_clock (hb i).1 (hb i).2 (ha i).1 (ha i).2 hf
  choose d C hd hC henv herr using hall
  apply (hdual d C hd hC henv).trans
  have hh := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => herr i)
  refine hh.trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  apply add_le_add le_rfl
  change n * (eps/(n+1)) ≤ eps
  have hr : n * (eps/(n+1)) = (n/(n+1))*eps := by ring
  rw [hr]
  exact mul_le_of_le_one_left he.le ((div_le_one hnp).2 (by linarith))

#print axioms closed_weighted_qubit_application
#print axioms epsilon_clock
end PlatypusV2.PlaneClosedWeight

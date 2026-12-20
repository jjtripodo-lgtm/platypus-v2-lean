module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Proof development for the named mathematical module.



 -/
namespace PlatypusV2.M4IntervalTail

noncomputable def curvatureAux (r y q : ℝ) : ℝ :=
  3 - r + 1 / y - 3*q/(q-1) - 3*(1-r)*q/(q+2)

/-- Actual logarithm of the qutrit bead in the schedule parametrization. -/
noncomputable def logBead (y q : ℝ) : ℝ := -2*y - Real.log (1+2/q)

/-- Logarithm of the normalized envelope scale K(1/3)^r. The identity
of log-bead coordinates is checked below. -/
noncomputable def logTailScale (a t : ℝ) : ℝ :=
  let r := 1-t
  let y := a/r
  let q := Real.exp (3*y)
  Real.log 9 + Real.log y + 2*y - Real.log (q-1)
    + (1-r)*(y-Real.log (q+2)) - Real.log r - r*Real.log 3

theorem logBead_equiv (y : ℝ) :
    logBead y (Real.exp (3*y)) = y - Real.log (Real.exp (3*y)+2) := by
  have he := Real.exp_pos (3*y)
  unfold logBead
  rw [show (1:ℝ)+2/Real.exp (3*y) = (Real.exp (3*y)+2)/Real.exp (3*y) by
    field_simp]
  rw [Real.log_div (by positivity) he.ne', Real.log_exp]
  ring

theorem hasDerivAt_logTailScale (a t : ℝ) (ha : 0 < a) (ht : t < 1) :
    HasDerivAt (logTailScale a)
      ((let r := 1-t; let y := a/r
        r*(logBead y (Real.exp (3*y)) + Real.log 3)
          + y*curvatureAux r y (Real.exp (3*y)) + 1) / (1-t)) t := by
  let r : ℝ → ℝ := fun x => 1-x
  let y : ℝ → ℝ := fun x => a/r x
  let q : ℝ → ℝ := fun x => Real.exp (3*y x)
  have hp : 0 < r t := by dsimp [r]; linarith
  have hy₀ : 0 < y t := div_pos ha hp
  have hq₀ : 1 < q t := by
    apply Real.one_lt_exp_iff.mpr
    positivity
  have hr : HasDerivAt r (-1) t := by
    simpa [r] using (hasDerivAt_id t).const_sub 1
  have hy : HasDerivAt y (y t / r t) t := by
    convert (hasDerivAt_const t a).div hr hp.ne' using 1
    unfold y
    field_simp
    ring
  have hq : HasDerivAt q (Real.exp (3*y t)*(3*(y t/r t))) t := by
    exact (hy.const_mul 3).exp
  have hin : (q t + 2) ≠ 0 := by linarith
  have hdec : (q t - 1) ≠ 0 := by linarith
  have hylog := hy.log hy₀.ne'
  have hqm := (hq.sub_const 1).log hdec
  have hqp := (hq.add_const 2).log hin
  have hbead := hy.sub hqp
  have hrlog := hr.log hp.ne'
  have hone := hr.const_sub 1
  have hfinal := (((((hylog.const_add (Real.log 9)).add (hy.const_mul 2)).sub hqm).add
    (hone.mul hbead)).sub hrlog).sub (hr.mul_const (Real.log 3))
  convert hfinal using 1
  · rfl
  · change (r t * (logBead (y t) (q t) + Real.log 3) +
      y t * curvatureAux (r t) (y t) (q t) + 1) / r t = _
    rw [show logBead (y t) (q t) = y t - Real.log (q t + 2) by exact logBead_equiv _]
    unfold curvatureAux
    simp only [show Real.exp (3*y t) = q t by rfl, Pi.sub_apply, neg_neg, one_mul]
    field_simp [hp.ne', hy₀.ne', hdec, hin]
    ring

#print axioms logBead_equiv
#print axioms hasDerivAt_logTailScale

/-- The exact positive scale whose logarithm the interval proof differentiates. -/
noncomputable def tailScale (a t : ℝ) : ℝ :=
  let r := 1-t
  let y := a/r
  let q := Real.exp (3*y)
  ((9 * y * Real.exp (2*y)/(q-1))*Real.exp ((1-r)*logBead y q)/r) *
    Real.exp (-r*Real.log 3)

theorem tailScale_pos (a t : ℝ) (ha : 0 < a) (ht : t < 1) :
    0 < tailScale a t := by
  have hr : (0 : ℝ) < 1-t := sub_pos.mpr ht
  have hy : 0 < a/(1-t) := div_pos ha hr
  have hq : 0 < Real.exp (3*(a/(1-t)))-1 :=
    sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))
  unfold tailScale
  positivity

theorem log_tailScale_eq (a t : ℝ) (ha : 0 < a) (ht : t < 1) :
    Real.log (tailScale a t) = logTailScale a t := by
  have hr : (0 : ℝ) < 1-t := sub_pos.mpr ht
  have hy : 0 < a/(1-t) := div_pos ha hr
  have hq : 0 < Real.exp (3*(a/(1-t)))-1 :=
    sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))
  unfold tailScale logTailScale
  dsimp only
  rw [Real.log_mul (by positivity) (by positivity), Real.log_div (by positivity) hr.ne',
    Real.log_mul (by positivity) (by positivity), Real.log_div (by positivity) hq.ne',
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) hy.ne']
  simp only [Real.log_exp, logBead_equiv]
  ring

#print axioms curvatureAux
#print axioms logBead
#print axioms tailScale_pos
#print axioms log_tailScale_eq
end PlatypusV2.M4IntervalTail

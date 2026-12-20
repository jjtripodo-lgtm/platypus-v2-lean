module
public import PlatypusV2.M4QutritProfile
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace PlatypusV2.M4TripleEntropy
open Set PlatypusV2.M4QutritProfile
noncomputable def discriminant (p x : ℝ) := (1-x)^2 - 4*p/x
noncomputable def upperRoot (p x : ℝ) := (1-x + Real.sqrt (discriminant p x))/2
noncomputable def lowerRoot (p x : ℝ) := (1-x - Real.sqrt (discriminant p x))/2
noncomputable def rootEntropy (p x : ℝ) :=
  Real.negMulLog x + Real.negMulLog (upperRoot p x) + Real.negMulLog (lowerRoot p x)

theorem root_identities {p x : ℝ} (hd : 0 ≤ discriminant p x) :
    upperRoot p x + lowerRoot p x = 1-x ∧ upperRoot p x * lowerRoot p x = p/x := by
  constructor
  · unfold upperRoot lowerRoot; ring
  · unfold upperRoot lowerRoot
    have h := Real.sq_sqrt hd
    have hh : Real.sqrt (discriminant p x)^2 = (1-x)^2-4*p/x := h
    calc
      _ = ((1-x)^2-Real.sqrt (discriminant p x)^2)/4 := by ring
      _ = _ := by rw [hh]; ring

theorem convex_log_secant_numerator {x y z : ℝ} (hz : 0 ≤ z) (hzy : z < y) (hyx : y ≤ x) :
    0 ≤ (y-z)*(x*Real.log x) - (x-z)*(y*Real.log y) + (x-y)*(z*Real.log z) := by
  have hD : 0 < x-z := by linarith
  have hA : 0 ≤ (y-z)/(x-z) := by positivity
  have hB : 0 ≤ (x-y)/(x-z) := div_nonneg (sub_nonneg.mpr hyx) hD.le
  have hsum : (y-z)/(x-z) + (x-y)/(x-z) = 1 := by field_simp; ring
  have hy : (y-z)/(x-z)*x + (x-y)/(x-z)*z = y := by field_simp; ring
  have h := Real.convexOn_mul_log.2 (show x ∈ Ici (0:ℝ) from (show 0≤x by linarith))
    (show z ∈ Ici (0:ℝ) from hz) hA hB hsum
  simp only [smul_eq_mul] at h
  rw [hy] at h
  have hh := mul_le_mul_of_nonneg_left h hD.le
  field_simp [hD.ne'] at hh
  nlinarith

theorem rootEntropy_derivative_formula {p x : ℝ} (hx : 0 < x)
    (hd : 0 < discriminant p x) (hz : 0 < lowerRoot p x) :
    let y := upperRoot p x; let z := lowerRoot p x
    HasDerivAt (rootEntropy p)
      (-((y-z)*(x*Real.log x) - (x-z)*(y*Real.log y) + (x-y)*(z*Real.log z)) /
        (x*(y-z))) x := by
  dsimp only
  let y := upperRoot p x
  let z := lowerRoot p x
  let s := Real.sqrt (discriminant p x)
  have hs : 0 < s := Real.sqrt_pos.2 hd
  have hyz : y-z = s := by unfold y z upperRoot lowerRoot s; ring
  have hys : y-z ≠ 0 := hyz ▸ hs.ne'
  have hpos : 0 < y := by linarith
  obtain ⟨hSum,hProd⟩ := root_identities hd.le
  change y+z=1-x at hSum
  change y*z=p/x at hProd
  have hs₂ : s^2 = (1-x)^2-4*p/x := Real.sq_sqrt hd.le
  have hp : p=x*y*z := by field_simp at hProd; nlinarith
  have hD : HasDerivAt (discriminant p) (2*(x-1)+4*p/x^2) x := by
    have h := ((((hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id x)).pow 2).sub
      ((hasDerivAt_const x (4*p)).div (hasDerivAt_id x) hx.ne'))
    convert h using 1
    · funext q; rfl
    · simp
      ring
  have hS := hD.sqrt hd.ne'
  have hY := (((hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id x)).add hS).div_const 2
  have hZ := (((hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id x)).sub hS).div_const 2
  have hy' : HasDerivAt (upperRoot p) (-(x-z)*y/(x*s)) x := by
    convert hY using 1
    · funext q; rfl
    · change -(x-z)*y/(x*s) = ((0-1)+(2*(x-1)+4*p/x^2)/(2*s))/2
      rw [hp,← hyz,show x-1 = -(y+z) by linarith]
      field_simp [hx.ne',hys]
      ring
  have hz' : HasDerivAt (lowerRoot p) ((x-y)*z/(x*s)) x := by
    convert hZ using 1
    · funext q; rfl
    · change (x-y)*z/(x*s) = ((0-1)-(2*(x-1)+4*p/x^2)/(2*s))/2
      rw [hp,← hyz,show x-1 = -(y+z) by linarith]
      field_simp [hx.ne',hys]
      ring
  have h := ((Real.hasDerivAt_negMulLog hx.ne').add
    ((Real.hasDerivAt_negMulLog hpos.ne').comp x hy')).add
    ((Real.hasDerivAt_negMulLog hz.ne').comp x hz')
  convert h using 1
  · funext q; rfl
  · change -((y-z)*(x*Real.log x) - (x-z)*(y*Real.log y) + (x-y)*(z*Real.log z)) /
      (x*(y-z)) = _
    rw [hyz]
    field_simp
    rw [←hyz]
    ring

theorem fixed_product_entropy_min {a b c : ℝ}
    (hc : 0<c) (hcb : c≤b) (hba : b≤a) (hsum : a+b+c=1) :
    ∃ X ∈ Icc (1/3:ℝ) 1, cubeBead X = a*b*c ∧
      ternaryEntropy X ≤ Real.negMulLog a + Real.negMulLog b + Real.negMulLog c := by
  have ha0 : 0<a := by linarith
  have hb0 : 0<b := by linarith
  have ha : a ∈ Icc (1/3:ℝ) 1 := ⟨by linarith,by linarith⟩
  let p := a*b*c
  have hp : 0<p := by unfold p; positivity
  have hpa : p ≤ cubeBead a := by
    unfold p cubeBead
    rw [mul_assoc a b c]
    apply mul_le_mul_of_nonneg_left _ ha0.le
    nlinarith [sq_nonneg (b-c)]
  have hmax : cubeBead a ≤ 1/27 := by
    have hh := cubeBead_strictAnti.antitoneOn (show (1/3:ℝ) ∈ Icc (1/3) 1 by norm_num) ha ha.1
    norm_num [cubeBead] at hh
    exact hh
  obtain ⟨X,hX,hXeq⟩ := cubeBead_preimage ⟨hp.le,hpa.trans hmax⟩
  have haX : a ≤ X := (cubeBead_strictAnti.le_iff_ge hX ha).mp (hXeq ▸ hpa)
  have hX1 : X < 1 := by
    rcases hX.2.lt_or_eq with h | rfl
    · exact h
    · norm_num [cubeBead] at hXeq
      linarith
  have hd (x : ℝ) (hx : x ∈ Icc a X) : 0 ≤ discriminant p x := by
    have hxmem : x ∈ Icc (1/3:ℝ) 1 := ⟨ha.1.trans hx.1,hx.2.trans hX.2⟩
    have hx0 : 0<x := ha0.trans_le hx.1
    have h := cubeBead_strictAnti.antitoneOn hxmem hX hx.2
    rw [hXeq] at h
    unfold cubeBead at h
    unfold discriminant
    have hh : 4*p ≤ (1-x)^2*x := by nlinarith
    exact sub_nonneg.mpr (by rwa [div_le_iff₀ hx0])
  have hdi (x : ℝ) (hx : x ∈ Ioo a X) : 0 < discriminant p x := by
    have hxmem : x ∈ Icc (1/3:ℝ) 1 := ⟨ha.1.trans hx.1.le,hx.2.le.trans hX.2⟩
    have hx0 : 0<x := ha0.trans hx.1
    have h := cubeBead_strictAnti hxmem hX hx.2
    rw [hXeq] at h
    unfold cubeBead at h
    unfold discriminant
    exact sub_pos.mpr ((div_lt_iff₀ hx0).2 (by nlinarith))
  have hroots (x : ℝ) (hx : x ∈ Icc a X) :
      0 < lowerRoot p x ∧ lowerRoot p x ≤ upperRoot p x ∧ upperRoot p x ≤ x := by
    have hx0 : 0<x := ha0.trans_le hx.1
    have hxa : 1/3 ≤ x := ha.1.trans hx.1
    have hxx : x < 1 := hx.2.trans_lt hX1
    obtain ⟨hS,hP⟩ := root_identities (hd x hx)
    have hry : lowerRoot p x ≤ upperRoot p x := by
      unfold lowerRoot upperRoot
      linarith [Real.sqrt_nonneg (discriminant p x)]
    have hrz : 0 < lowerRoot p x := by
      by_contra! hh
      have hpos : 0 < upperRoot p x := by linarith
      have hn := mul_nonpos_of_nonneg_of_nonpos hpos.le hh
      rw [hP] at hn
      exact (not_lt_of_ge hn) (div_pos hp hx0)
    refine ⟨hrz,hry,?_⟩
    have hmono : a^2*(2*a-1) ≤ x^2*(2*x-1) := by
      have hK : 0 ≤ 2*(x^2+x*a+a^2)-(x+a) := by
        have h₀ := mul_nonneg (sub_nonneg.mpr hxa) (sub_nonneg.mpr ha.1)
        nlinarith [sq_nonneg (x-1/3),sq_nonneg (a-1/3)]
      nlinarith [mul_nonneg (sub_nonneg.mpr hx.1) hK]
    have hAt : 0 ≤ p+a^2*(2*a-1) := by
      have hh := mul_nonneg (mul_nonneg ha0.le (sub_nonneg.mpr hba))
        (sub_nonneg.mpr (hcb.trans hba))
      unfold p
      nlinarith [congrArg (fun s : ℝ => s*a^2) hsum]
    have hD : discriminant p x ≤ (3*x-1)^2 := by
      unfold discriminant
      have h : 0 ≤ p+x^2*(2*x-1) := by linarith
      apply (mul_le_mul_iff_right₀ hx0).mp
      calc
        x*((1-x)^2-4*p/x) = (1-x)^2*x-4*p := by field_simp
        _ ≤ x*(3*x-1)^2 := by nlinarith
    have hs : Real.sqrt (discriminant p x) ≤ 3*x-1 := by
      have hs2 := Real.sq_sqrt (hd x hx)
      nlinarith [Real.sqrt_nonneg (discriminant p x)]
    unfold upperRoot
    linarith
  have hdec : AntitoneOn (rootEntropy p) (Icc a X) := by
    have hDE (x : ℝ) (hx : x ∈ Ioo a X) :
        HasDerivAt (rootEntropy p)
          (-((upperRoot p x-lowerRoot p x)*(x*Real.log x) -
            (x-lowerRoot p x)*(upperRoot p x*Real.log (upperRoot p x)) +
            (x-upperRoot p x)*(lowerRoot p x*Real.log (lowerRoot p x))) /
            (x*(upperRoot p x-lowerRoot p x))) x :=
      rootEntropy_derivative_formula (ha0.trans hx.1) (hdi x hx)
        (hroots x ⟨hx.1.le,hx.2.le⟩).1
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · have hD : ContinuousOn (discriminant p) (Icc a X) := by
        unfold discriminant
        exact ((continuous_const.sub continuous_id).pow 2).continuousOn.sub
          (continuousOn_const.div continuousOn_id (fun x hx => (ha0.trans_le hx.1).ne'))
      have hsqrt := Real.continuous_sqrt.comp_continuousOn hD
      have hy : ContinuousOn (upperRoot p) (Icc a X) :=
        ((continuous_const.sub continuous_id).continuousOn.add hsqrt).div_const 2
      have hz : ContinuousOn (lowerRoot p) (Icc a X) :=
        ((continuous_const.sub continuous_id).continuousOn.sub hsqrt).div_const 2
      exact (Real.continuous_negMulLog.continuousOn.add
        (Real.continuous_negMulLog.comp_continuousOn hy)).add
        (Real.continuous_negMulLog.comp_continuousOn hz)
    · intro x hx
      rw [interior_Icc] at hx
      exact (hDE x hx).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hDE x hx).deriv]
      have hh := hroots x ⟨hx.1.le,hx.2.le⟩
      have hzy : lowerRoot p x < upperRoot p x := by
        have hs := Real.sqrt_pos.mpr (hdi x hx)
        unfold lowerRoot upperRoot
        linarith
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr
        (convex_log_secant_numerator hh.1.le hzy hh.2.2))
        (mul_nonneg (ha0.trans hx.1).le (sub_nonneg.mpr hzy.le))
  have hDa : discriminant p a = (b-c)^2 := by
    unfold discriminant p
    field_simp
    have he : 1-a = b+c := by linarith
    rw [he]
    ring
  have hDX : discriminant p X = 0 := by
    have hX0 : 0 < X := ha0.trans_le haX
    unfold discriminant
    unfold cubeBead at hXeq
    field_simp
    nlinarith
  have hEnd : rootEntropy p X = ternaryEntropy X := by
    unfold rootEntropy upperRoot lowerRoot ternaryEntropy
    rw [hDX,Real.sqrt_zero,add_zero,sub_zero]
    have hpos : 0 < 1-X := by linarith
    have hlog := Real.log_div hpos.ne' (by norm_num : (2:ℝ)≠0)
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    unfold Real.negMulLog
    rw [hlog]
    ring
  have hStart : rootEntropy p a = Real.negMulLog a + Real.negMulLog b + Real.negMulLog c := by
    unfold rootEntropy upperRoot lowerRoot
    rw [hDa,Real.sqrt_sq (sub_nonneg.mpr hcb)]
    rw [show (1-a+(b-c))/2=b by linarith,show (1-a-(b-c))/2=c by linarith]
  exact ⟨X,hX,hXeq, by rw [←hEnd,←hStart]; exact hdec ⟨le_rfl,haX⟩ ⟨haX,le_rfl⟩ haX⟩

#print axioms fixed_product_entropy_min
#print axioms convex_log_secant_numerator
#print axioms rootEntropy_derivative_formula
end PlatypusV2.M4TripleEntropy

module
public import PlatypusV2.StableNumerals
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

local notation "r2ₛ" => (@OfNat.ofNat ℝ 2 (@instOfNatAtLeastTwo ℝ 2 Real.instNatCast PlatypusV2.StableNumerals.two))
local notation "r3ₛ" => (@OfNat.ofNat ℝ 3 (@instOfNatAtLeastTwo ℝ 3 Real.instNatCast PlatypusV2.StableNumerals.three))
namespace PlatypusV2.M4QutritProfile
open Set
noncomputable def cubeBead (x : ℝ) : ℝ := x * ((1-x)/r2ₛ)^2
noncomputable def ternaryEntropy (x : ℝ) : ℝ := Real.binEntropy x + (1-x)*Real.log r2ₛ

theorem cubeBead_strictAnti : StrictAntiOn cubeBead (Icc (1/3) 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
  · unfold cubeBead
    fun_prop
  · intro x hx
    rw [interior_Icc] at hx
    have hd : HasDerivAt cubeBead ((1-x)*(1-3*x)/4) x := by
      unfold cubeBead
      convert (hasDerivAt_id x).mul
        ((((hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id x)).div_const 2).pow 2) using 1
      · funext y
        rfl
      · simp
        ring
    rw [hd.deriv]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by linarith [hx.2]) (by linarith [hx.1])) (by norm_num)

theorem ternaryEntropy_strictAnti : StrictAntiOn ternaryEntropy (Icc (1/3) 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
  · exact (Real.binEntropy_continuous.add
      ((continuous_const.sub continuous_id).mul continuous_const)).continuousOn
  · intro x hx
    rw [interior_Icc] at hx
    have hx0 : 0 < x := by linarith [hx.1]
    have hx1 : 0 < 1-x := by linarith [hx.2]
    have hd := (Real.hasDerivAt_binEntropy (ne_of_gt hx0) (ne_of_lt hx.2)).add
      (((hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id x)).mul_const (Real.log 2))
    have hd' : HasDerivAt ternaryEntropy _ x := hd
    change deriv ternaryEntropy x < 0
    rw [hd'.deriv]
    have hlog : Real.log (1-x) < Real.log (2*x) :=
      Real.strictMonoOn_log (show (1-x) ∈ Ioi (0:ℝ) from hx1)
        (show 2*x ∈ Ioi (0:ℝ) from by simpa only [mem_Ioi] using mul_pos (by norm_num : (0:ℝ)<2) hx0)
        (by linarith [hx.1])
    rw [Real.log_mul (by norm_num) hx0.ne'] at hlog
    linarith

theorem cubeBead_preimage {a : ℝ} (ha : a ∈ Icc (0:ℝ) (1/27)) :
    ∃ x ∈ Icc (1/3:ℝ) 1, cubeBead x = a := by
  have hc : Continuous cubeBead := by unfold cubeBead; fun_prop
  have he0 : cubeBead 1 = 0 := by norm_num [cubeBead]
  have he1 : cubeBead (1/3) = 1/27 := by norm_num [cubeBead]
  have hI := (isConnected_Icc (show (1/3:ℝ) ≤ 1 by norm_num)).image cubeBead hc.continuousOn
  apply hI.isPreconnected.ordConnected.out
    (show cubeBead 1 ∈ cubeBead '' Icc (1/3:ℝ) 1 from ⟨1,by norm_num,rfl⟩)
    (show cubeBead (1/3) ∈ cubeBead '' Icc (1/3:ℝ) 1 from ⟨1/3,by norm_num,rfl⟩)
  rwa [he0,he1]

noncomputable def clampCube (u : ℝ) : ℝ := max 0 (min (1/27) (u^3))

theorem clampCube_range (u : ℝ) : clampCube u ∈ Icc 0 (1/27) :=
  ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩

theorem qutritCoord_exists (u : ℝ) :
    ∃ x ∈ Icc (1/r3ₛ) 1, cubeBead x = clampCube u :=
  cubeBead_preimage (clampCube_range u)

noncomputable def qutritCoord (u : ℝ) : ℝ :=
  @Exists.choose ℝ (fun x => x ∈ Icc (1/r3ₛ) 1 ∧ cubeBead x = clampCube u)
    (qutritCoord_exists u)
theorem qutritCoord_range (u : ℝ) : qutritCoord u ∈ Icc (1/3) 1 :=
  (cubeBead_preimage (clampCube_range u)).choose_spec.1
theorem qutritCoord_eq (u : ℝ) : cubeBead (qutritCoord u) = clampCube u :=
  (cubeBead_preimage (clampCube_range u)).choose_spec.2

noncomputable def fQ (u : ℝ) : ℝ := ternaryEntropy (qutritCoord u)

theorem fQ_monotone : Monotone fQ := by
  intro u w huw
  have hc : clampCube u ≤ clampCube w := by
    unfold clampCube
    apply max_le_max_left
    apply min_le_min_left
    have hnn : 0 ≤ w^2 + w*u + u^2 := by nlinarith [sq_nonneg (w+u), sq_nonneg w, sq_nonneg u]
    nlinarith [mul_nonneg (sub_nonneg.mpr huw) hnn]
  have hj : qutritCoord w ≤ qutritCoord u := by
    apply (cubeBead_strictAnti.le_iff_ge (qutritCoord_range u) (qutritCoord_range w)).mp
    simpa only [qutritCoord_eq] using hc
  exact ternaryEntropy_strictAnti.antitoneOn (qutritCoord_range w) (qutritCoord_range u) hj

theorem fQ_physical_profile {u x : ℝ} (hu : u ∈ Icc 0 (1/3))
    (hx : x ∈ Icc (1/3) 1) (he : cubeBead x = u^3) : fQ u = ternaryEntropy x := by
  have hc : clampCube u = u^3 := by
    unfold clampCube
    rw [min_eq_right (by nlinarith [pow_le_pow_left₀ hu.1 hu.2 3]), max_eq_right (pow_nonneg hu.1 _)]
  have h := (cubeBead_strictAnti.injOn (qutritCoord_range u) hx)
    (by rw [qutritCoord_eq,hc,he])
  rw [fQ,h]

#print axioms fQ_monotone
#print axioms fQ_physical_profile
end PlatypusV2.M4QutritProfile

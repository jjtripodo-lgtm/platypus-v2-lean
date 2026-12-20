module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Proof development for the named mathematical module.








 -/
namespace PlatypusV2.M4PlasticGroundStandalone

theorem plastic_polynomial_strictMono :
    StrictMonoOn (fun x : ℝ => x^3-x^2-1) (Set.Ici 1) := by
  intro x hx y hy hxy
  have hx₀ : 1 ≤ x := hx
  have hy₀ : 1 ≤ y := hy
  have hp : 0 < y^2 + y*x + x^2 - y - x := by
    nlinarith [mul_nonneg (show 0 ≤ x-1 by linarith) (show 0 ≤ x by linarith),
      mul_nonneg (show 0 ≤ y-1 by linarith) (show 0 ≤ y by linarith),
      mul_nonneg (show 0 ≤ x-1 by linarith) (show 0 ≤ y by linarith)]
  have hmul := mul_pos (sub_pos.mpr hxy) hp
  dsimp
  linarith [show y^3 - y^2 - 1 - (x^3 - x^2 - 1) =
    (y-x)*(y^2+y*x+x^2-y-x) by ring]

private noncomputable def aLo : ℝ := 38224508584003/10^14
private noncomputable def aHi : ℝ := 38224508584005/10^14
private noncomputable def Rlo : ℝ := 1465571231876767/10^15
private noncomputable def Rhi : ℝ := 1465571231876769/10^15

private theorem log_Rlo : aLo ≤ Real.log Rlo := by
  have h := Real.sum_range_le_log_div (x := (Rlo-1)/(Rlo+1))
    (by norm_num [Rlo]) (by norm_num [Rlo]) 14
  rw [show (1+(Rlo-1)/(Rlo+1))/(1-(Rlo-1)/(Rlo+1)) = Rlo by norm_num [Rlo]] at h
  norm_num [Finset.sum_range_succ,Rlo,aLo] at h ⊢
  linarith

private theorem log_Rhi : Real.log Rhi ≤ aHi := by
  have h := Real.log_div_le_sum_range_add (x := (Rhi-1)/(Rhi+1))
    (by norm_num [Rhi]) (by norm_num [Rhi]) 14
  rw [show (1+(Rhi-1)/(Rhi+1))/(1-(Rhi-1)/(Rhi+1)) = Rhi by norm_num [Rhi]] at h
  norm_num [Finset.sum_range_succ,Rhi,aHi] at h ⊢
  linarith

theorem plastic_ground (R : ℝ) (hR : 1 < R) (hroot : R^3=R^2+1) :
    (38224508584003/10^14:ℝ) ≤ Real.log R ∧ Real.log R ≤ (38224508584005/10^14:ℝ) := by
  have hL : Rlo ≤ R := by
    by_contra! h
    have h' := plastic_polynomial_strictMono hR.le (by norm_num [Rlo] : Rlo ∈ Set.Ici 1) h
    norm_num [Rlo] at h'
    linarith
  have hU : R ≤ Rhi := by
    by_contra! h
    have h' := plastic_polynomial_strictMono (by norm_num [Rhi] : Rhi ∈ Set.Ici 1) hR.le h
    norm_num [Rhi] at h'
    linarith
  exact ⟨log_Rlo.trans (Real.log_le_log (by norm_num [Rlo]) hL),
    (Real.log_le_log (by linarith) hU).trans log_Rhi⟩

/-- The original two-inequality statement is definitionally the closed
interval required by the sharp numerical anchor. No extra rounding occurs
between the two formulations. -/
theorem ground_statement_equiv (a : ℝ) :
    ((38224508584003/10^14:ℝ) ≤ a ∧ a ≤ (38224508584005/10^14:ℝ)) ↔
      a ∈ Set.Icc (38224508584003/10^14:ℝ) (38224508584005/10^14:ℝ) :=
  Iff.rfl

theorem plastic_ground_mem (R : ℝ) (hR : 1 < R) (hroot : R^3=R^2+1) :
    Real.log R ∈ Set.Icc (38224508584003/10^14:ℝ) (38224508584005/10^14:ℝ) :=
  (ground_statement_equiv (Real.log R)).mp (plastic_ground R hR hroot)

#print axioms plastic_polynomial_strictMono
#print axioms plastic_ground
#print axioms ground_statement_equiv
#print axioms plastic_ground_mem
end PlatypusV2.M4PlasticGroundStandalone

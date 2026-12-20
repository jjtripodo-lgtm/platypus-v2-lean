module

public import PlatypusV2.M4LateLiteralData
public import PlatypusV2.M4RationalEvaluatorSound
public import PlatypusV2.M4PlasticGroundStandalone
public import PlatypusV2.M4NativeLateBlock

@[expose] public section

namespace PlatypusV2.M4LateLiteralSound
open M4RationalInterpreter M4ActualGrid M4LateLiteralData M4NativeLateBlock

theorem root_mem (R : ℝ) (hR : 1 < R) (hroot : R^3=R^2+1) :
    rootBox.Mem (Real.log R) := by
  have h := M4PlasticGroundStandalone.plastic_ground R hR hroot
  norm_num [rootBox,Box.Mem] at h ⊢
  exact h

theorem point (p : Fin 24) (hp : Accepted p) (R : ℝ)
    (hR : 1 < R) (hroot : R^3=R^2+1) :
    F.real (left p) 0 (Real.log R) ≤ (exactUpper p:ℝ) := by
  have heq : ((timeQ p:ℚ):ℝ) = left p := by
    simp [timeQ,left,Nat.cast_add]
  have hT : (timeBox p).Mem (left p) := by
    exact ⟨heq.le,heq.ge⟩
  have hY : zeroBox.Mem (0:ℝ) := by norm_num [zeroBox,Box.Mem]
  have h := (Expr.sound (timeBox p) zeroBox rootBox (left p) 0 (Real.log R)
    hT hY (root_mem R hR hroot) F (resultBox p) hp.1).2
  rw [hp.2] at h
  exact h

noncomputable def cap (p : Fin 24) : ℝ := max 0 (exactUpper p:ℝ)

theorem block (h : ∀ p : Fin 24, Accepted p) (R : ℝ)
    (hR : 1 < R) (hroot : R^3=R^2+1) :
    CheckedLateBlock R cap :=
  late_block_from_points R hR hroot cap (fun _ => le_max_left _ _)
    (fun p => (point p (h p) R hR hroot).trans (le_max_right _ _))

#print axioms root_mem
#print axioms point
#print axioms block
end PlatypusV2.M4LateLiteralSound

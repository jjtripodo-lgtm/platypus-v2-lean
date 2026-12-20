module

public import PlatypusV2.M4ActualGridAST
public import PlatypusV2.M4RationalEvaluator

@[expose] public section

/-! Proof development for the named mathematical module.


 -/
namespace PlatypusV2.M4RowZeroLiteralPilot
open M4RationalInterpreter M4ActualGrid

def aBox : Box := ⟨38224508584003/10^14, 38224508584005/10^14⟩

def guardA (z : Expr) : Expr :=
  (slope z).mul (.exp (.mul (.add (.const 1) (.neg r)) (ell z)))

def boundaryMid : Box := ⟨6090266541455019/1000000000000000000, 6090266544213543/1000000000000000000⟩

set_option maxHeartbeats 0 in
theorem boundaryMid_eval :
    F.box ⟨1/512, 1/512⟩ ⟨0, 0⟩ aBox = some boundaryMid := by
  decide +kernel

def boundaryDt : Box := ⟨-7807328235181677/500000000000000000, 8093824460282473/500000000000000000⟩

set_option maxHeartbeats 0 in
theorem boundaryDt_eval :
    Ft.box ⟨0, 1/256⟩ ⟨0, 0⟩ aBox = some boundaryDt := by
  decide +kernel

def rightMid : Box := ⟨15133969630303369/1000000000000000000, 3783492407634419/250000000000000000⟩

set_option maxHeartbeats 0 in
theorem rightMid_eval :
    F.box ⟨0, 0⟩ ⟨549/512, 549/512⟩ aBox = some rightMid := by
  decide +kernel

def rightDy : Box := ⟨-6698229723513807/250000000000000000, 13459743013225699/500000000000000000⟩

set_option maxHeartbeats 0 in
theorem rightDy_eval :
    Fy.box ⟨0, 0⟩ ⟨274/256, 275/256⟩ aBox = some rightDy := by
  decide +kernel

def levelAtW : Box := ⟨860051443140003499/250000000000000000, 3440205772560634127/1000000000000000000⟩

set_option maxHeartbeats 0 in
theorem levelAtW_eval :
    (guardA w).box ⟨0, 0⟩ ⟨0, 0⟩ aBox = some levelAtW := by
  decide +kernel

def levelAtLo : Box := ⟨430234584847874699/125000000000000000, 137675067151319907/40000000000000000⟩

set_option maxHeartbeats 0 in
theorem levelAtLo_eval :
    (guardA .verticalVar).box ⟨0, 0⟩ ⟨274/256, 274/256⟩ aBox = some levelAtLo := by
  decide +kernel

def levelAtHi : Box := ⟨3439287290943123237/1000000000000000000, 3439287290943123321/1000000000000000000⟩

set_option maxHeartbeats 0 in
theorem levelAtHi_eval :
    (guardA .verticalVar).box ⟨0, 0⟩ ⟨275/256, 275/256⟩ aBox = some levelAtHi := by
  decide +kernel

def maxAbs (b : Box) : ℚ := max |b.lo| |b.hi|

def boundaryCap : ℚ := max 0 (boundaryMid.hi + maxAbs boundaryDt / 512)
def rightCap : ℚ := max 0 (rightMid.hi + maxAbs rightDy / 512)
def cap : ℚ := max boundaryCap rightCap

theorem lo_guard : levelAtW.hi ≤ levelAtLo.lo := by decide +kernel
theorem hi_guard : levelAtHi.hi < levelAtW.lo := by decide +kernel
theorem strip_order_start :
    (274/256 : ℚ) ≤ 275/256 ∧ aBox.hi/(1-0) ≤ 274/256 := by decide +kernel
theorem boundaryCap_eq : boundaryCap = 1567202059778949481/256000000000000000000 := by decide +kernel
theorem rightCap_eq : rightCap = 777551193686174151/51200000000000000000 := by decide +kernel
theorem cap_eq : cap = 777551193686174151/51200000000000000000 := by decide +kernel

#print axioms boundaryMid_eval
#print axioms boundaryDt_eval
#print axioms rightMid_eval
#print axioms rightDy_eval
#print axioms levelAtW_eval
#print axioms levelAtLo_eval
#print axioms levelAtHi_eval
#print axioms lo_guard
#print axioms hi_guard
#print axioms strip_order_start
#print axioms boundaryCap_eq
#print axioms rightCap_eq
#print axioms cap_eq
end PlatypusV2.M4RowZeroLiteralPilot

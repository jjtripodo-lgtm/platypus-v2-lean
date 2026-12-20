module

public import PlatypusV2.M4ActualGridAST
public import PlatypusV2.M4RationalEvaluator

@[expose] public section

/-! Original late-row point boxes. The endpoint table is an exact equality
target, not an inflated upper cap or a soundness premise. -/
namespace PlatypusV2.M4LateLiteralData
open M4RationalInterpreter M4ActualGrid

def timeQ (p : Fin 24) : ℚ := ((p.val+43 : ℕ):ℚ)/256
def timeBox (p : Fin 24) : Box := ⟨timeQ p,timeQ p⟩
def zeroBox : Box := ⟨0,0⟩
def rootBox : Box := ⟨38224508584003/10^14,38224508584005/10^14⟩
def resultBox (p : Fin 24) : Box :=
  (F.box (timeBox p) zeroBox rootBox).getD ⟨0,0⟩
def hiNumerator (p : Fin 24) : ℕ :=
  match p.val with
  | 0 => 4393139851195494
  | 1 => 4282837933998655
  | 2 => 4167404210061637
  | 3 => 4046657176896334
  | 4 => 3920408976150260
  | 5 => 3788465163990038
  | 6 => 3650624472940235
  | 7 => 3506678564857125
  | 8 => 3356411774705311
  | 9 => 3199600844793440
  | 10 => 3036014649112751
  | 11 => 2865413907409951
  | 12 => 2687550888612690
  | 13 => 2502169103212699
  | 14 => 2309002984198309
  | 15 => 2107777556113446
  | 16 => 1898208091806570
  | 17 => 1679999756417961
  | 18 => 1452847238138609
  | 19 => 1216434365259158
  | 20 => 970433709011103
  | 21 => 714506171687082
  | 22 => 448300559510250
  | _ => 171453139706987
def exactUpper (p : Fin 24) : ℚ := (hiNumerator p:ℚ)/10^18

def Accepted (p : Fin 24) : Prop :=
  F.box (timeBox p) zeroBox rootBox = some (resultBox p) ∧
  (resultBox p).hi = exactUpper p

instance (p : Fin 24) : Decidable (Accepted p) := by
  unfold Accepted
  infer_instance

end PlatypusV2.M4LateLiteralData

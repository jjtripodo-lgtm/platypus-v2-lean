module

public import PlatypusV2.M4EarlyBoundaryLiteralBatch0
public import PlatypusV2.M4EarlyBoundaryLiteralBatch1
public import PlatypusV2.M4EarlyBoundaryLiteralBatch2
public import PlatypusV2.M4EarlyBoundaryLiteralBatch3
public import PlatypusV2.M4EarlyBoundaryLiteralBatch4
public import PlatypusV2.M4EarlyBoundaryLiteralBatch5
public import PlatypusV2.M4EarlyBoundaryLiteralBatch6
public import Mathlib.Tactic.FinCases

@[expose] public section

namespace PlatypusV2.M4EarlyBoundaryLiterals
open M4RationalInterpreter M4ActualGrid

theorem mid_eval (j : Fin 42) :
    F.box (tMiddle j) zeroBox rootBox = some (mid j) := by
  fin_cases j
  · exact mid0_eval
  · exact mid1_eval
  · exact mid2_eval
  · exact mid3_eval
  · exact mid4_eval
  · exact mid5_eval
  · exact mid6_eval
  · exact mid7_eval
  · exact mid8_eval
  · exact mid9_eval
  · exact mid10_eval
  · exact mid11_eval
  · exact mid12_eval
  · exact mid13_eval
  · exact mid14_eval
  · exact mid15_eval
  · exact mid16_eval
  · exact mid17_eval
  · exact mid18_eval
  · exact mid19_eval
  · exact mid20_eval
  · exact mid21_eval
  · exact mid22_eval
  · exact mid23_eval
  · exact mid24_eval
  · exact mid25_eval
  · exact mid26_eval
  · exact mid27_eval
  · exact mid28_eval
  · exact mid29_eval
  · exact mid30_eval
  · exact mid31_eval
  · exact mid32_eval
  · exact mid33_eval
  · exact mid34_eval
  · exact mid35_eval
  · exact mid36_eval
  · exact mid37_eval
  · exact mid38_eval
  · exact mid39_eval
  · exact mid40_eval
  · exact mid41_eval

theorem dt_eval (j : Fin 42) :
    Ft.box (tWhole j) zeroBox rootBox = some (dt j) := by
  fin_cases j
  · exact dt0_eval
  · exact dt1_eval
  · exact dt2_eval
  · exact dt3_eval
  · exact dt4_eval
  · exact dt5_eval
  · exact dt6_eval
  · exact dt7_eval
  · exact dt8_eval
  · exact dt9_eval
  · exact dt10_eval
  · exact dt11_eval
  · exact dt12_eval
  · exact dt13_eval
  · exact dt14_eval
  · exact dt15_eval
  · exact dt16_eval
  · exact dt17_eval
  · exact dt18_eval
  · exact dt19_eval
  · exact dt20_eval
  · exact dt21_eval
  · exact dt22_eval
  · exact dt23_eval
  · exact dt24_eval
  · exact dt25_eval
  · exact dt26_eval
  · exact dt27_eval
  · exact dt28_eval
  · exact dt29_eval
  · exact dt30_eval
  · exact dt31_eval
  · exact dt32_eval
  · exact dt33_eval
  · exact dt34_eval
  · exact dt35_eval
  · exact dt36_eval
  · exact dt37_eval
  · exact dt38_eval
  · exact dt39_eval
  · exact dt40_eval
  · exact dt41_eval

#print axioms mid_eval
#print axioms dt_eval
end PlatypusV2.M4EarlyBoundaryLiterals

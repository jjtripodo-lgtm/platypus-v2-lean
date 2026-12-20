module

public import PlatypusV2.M4LateLiteralData
public import Mathlib.Tactic.FinCases

@[expose] public section

namespace PlatypusV2.M4LateLiteralCertified
open M4LateLiteralData
theorem point0 : Accepted (0 : Fin 24) := by decide +kernel
theorem point1 : Accepted (1 : Fin 24) := by decide +kernel
theorem point2 : Accepted (2 : Fin 24) := by decide +kernel
theorem point3 : Accepted (3 : Fin 24) := by decide +kernel
theorem point4 : Accepted (4 : Fin 24) := by decide +kernel
theorem point5 : Accepted (5 : Fin 24) := by decide +kernel
theorem point6 : Accepted (6 : Fin 24) := by decide +kernel
theorem point7 : Accepted (7 : Fin 24) := by decide +kernel
theorem point8 : Accepted (8 : Fin 24) := by decide +kernel
theorem point9 : Accepted (9 : Fin 24) := by decide +kernel
theorem point10 : Accepted (10 : Fin 24) := by decide +kernel
theorem point11 : Accepted (11 : Fin 24) := by decide +kernel
theorem point12 : Accepted (12 : Fin 24) := by decide +kernel
theorem point13 : Accepted (13 : Fin 24) := by decide +kernel
theorem point14 : Accepted (14 : Fin 24) := by decide +kernel
theorem point15 : Accepted (15 : Fin 24) := by decide +kernel
theorem point16 : Accepted (16 : Fin 24) := by decide +kernel
theorem point17 : Accepted (17 : Fin 24) := by decide +kernel
theorem point18 : Accepted (18 : Fin 24) := by decide +kernel
theorem point19 : Accepted (19 : Fin 24) := by decide +kernel
theorem point20 : Accepted (20 : Fin 24) := by decide +kernel
theorem point21 : Accepted (21 : Fin 24) := by decide +kernel
theorem point22 : Accepted (22 : Fin 24) := by decide +kernel
theorem point23 : Accepted (23 : Fin 24) := by decide +kernel

theorem all_points (p : Fin 24) : Accepted p := by
  fin_cases p <;> first | exact point0 | exact point1 | exact point2 | exact point3 | exact point4 | exact point5 | exact point6 | exact point7 | exact point8 | exact point9 | exact point10 | exact point11 | exact point12 | exact point13 | exact point14 | exact point15 | exact point16 | exact point17 | exact point18 | exact point19 | exact point20 | exact point21 | exact point22 | exact point23

#print axioms all_points
end PlatypusV2.M4LateLiteralCertified

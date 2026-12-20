module

public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Factorial.Basic

@[expose] public section

/-! Proof development for the named mathematical module.





 -/
namespace PlatypusV2.M4CompactCertificate
open scoped BigOperators

/-- Rational Taylor center used for exponential interval endpoints. -/
def expCenter (n : ℕ) (x : ℚ) : ℚ :=
  ∑ m ∈ Finset.range n, x^m / m.factorial

/-- Rational, outward exponential error radius on the unit interval. -/
def expRadius (n : ℕ) (x : ℚ) : ℚ :=
  |x|^n * ((n+1 : ℕ) / ((n.factorial : ℚ)*n))

/-- Rational half-log center at w=(x-1)/(x+1), for x≥1. -/
def logCenter (n : ℕ) (w : ℚ) : ℚ :=
  ∑ i ∈ Finset.range n, w^(2*i+1) / (2*i+1 : ℕ)

def logRadius (n : ℕ) (w : ℚ) : ℚ :=
  w^(2*n+1) / (1-w^2)

end PlatypusV2.M4CompactCertificate

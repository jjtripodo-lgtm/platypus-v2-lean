module

public import PlatypusV2.M4CompactArithmetic
public import PlatypusV2.M4ExprReal
public import Mathlib.Data.Rat.Floor

@[expose] public section

/-! Proof development for the named mathematical module.







 -/
namespace PlatypusV2.M4RationalInterpreter
open PlatypusV2.M4CompactCertificate

structure Box where
  lo : ℚ
  hi : ℚ
  deriving DecidableEq

def Box.add (a b : Box) : Box := ⟨a.lo+b.lo,a.hi+b.hi⟩

def Box.neg (a : Box) : Box := ⟨-a.hi,-a.lo⟩

def Box.mul (a b : Box) : Box :=
  ⟨min (min (a.lo*b.lo) (a.lo*b.hi)) (min (a.hi*b.lo) (a.hi*b.hi)),
   max (max (a.lo*b.lo) (a.lo*b.hi)) (max (a.hi*b.lo) (a.hi*b.hi))⟩

def Box.inv (a : Box) : Box := ⟨1/a.hi,1/a.lo⟩

def Box.expSmall (a : Box) : Box :=
  ⟨expCenter 18 a.lo-expRadius 18 a.lo,expCenter 18 a.hi+expRadius 18 a.hi⟩

def logW (x : ℚ) : ℚ := (x-1)/(x+1)

def logLo (x : ℚ) : ℚ := 2*logCenter 20 (logW x)

def logHi (x : ℚ) : ℚ := 2*(logCenter 20 (logW x)+logRadius 20 (logW x))

def Box.logGeOne (b : Box) : Box := ⟨logLo b.lo, logHi b.hi⟩

def Box.scaleInv8 (a : Box) : Box := ⟨a.lo/8,a.hi/8⟩

def Box.expWide (b : Box) : Box :=
  let c := b.scaleInv8.expSmall
  let d := c.mul c
  let e := d.mul d
  e.mul e

/-- Outward rounding on a fixed decimal lattice, independently of evaluation precision. -/
def precision : ℚ := 10^18

def Box.round (a : Box) : Box :=
  ⟨(⌊a.lo*precision⌋ : ℤ)/precision,(⌈a.hi*precision⌉ : ℤ)/precision⟩

def Expr.box (T Y A : Box) : Expr → Option Box
  | .const x => some ⟨x,x⟩ | .timeVar => some T | .verticalVar => some Y | .plasticLogVar => some A
  | .add x y => do return ((← x.box T Y A).add (← y.box T Y A)).round
  | .neg x => do return ((← x.box T Y A).neg).round
  | .mul x y => do return ((← x.box T Y A).mul (← y.box T Y A)).round
  | .inv x => do
      let b ← x.box T Y A
      if 0 < b.lo then some b.inv.round else none
  | .exp x => do
      let b ← x.box T Y A
      if |b.lo| ≤ 8 ∧ |b.hi| ≤ 8 then some b.expWide.round else none
  | .log x => do
      let b ← x.box T Y A
      if 1 ≤ b.lo then some b.logGeOne.round else none

end PlatypusV2.M4RationalInterpreter

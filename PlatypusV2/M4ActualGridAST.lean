module

public import PlatypusV2.M4ExprReal

@[expose] public section

/-! Proof development for the named mathematical module.

 -/
namespace PlatypusV2.M4ActualGrid
open M4RationalInterpreter
local infixl:65 " ⊞ " => Expr.add
local infixl:70 " ⊡ " => Expr.mul
local infixl:65 " ⊟ " => fun x y => Expr.add x (Expr.neg y)
local infixl:70 " ⊘ " => fun x y => Expr.mul x (Expr.inv y)
local notation "Q" => Expr.const

def ell (x : Expr) : Expr := Q (-2) ⊡ x ⊟ .log (Q 1 ⊞ Q 2 ⊡ .exp (Q (-3) ⊡ x))
def bead (x : Expr) : Expr :=
  .log (Q 1 ⊞ Q 2 ⊡ .exp (Q (-3) ⊡ x)) ⊞ Q 6 ⊡ x ⊘ (.exp (Q 3 ⊡ x) ⊞ Q 2)
def slope (x : Expr) : Expr := Q 9 ⊡ x ⊡ .exp (Q 2 ⊡ x) ⊘ (.exp (Q 3 ⊡ x) ⊟ Q 1)
def curvature (r x : Expr) : Expr :=
  let ex := Expr.exp (Q 3 ⊡ x)
  Q 3 ⊟ r ⊞ .inv x ⊟ Q 3 ⊡ ex ⊘ (ex ⊟ Q 1) ⊟ Q 3 ⊡ (Q 1 ⊟ r) ⊡ ex ⊘ (ex ⊞ Q 2)
def r : Expr := Q 1 ⊟ .timeVar
def w : Expr := .plasticLogVar ⊘ r
def L : Expr := ell w
def K : Expr := slope w ⊡ .exp ((Q 1 ⊟ r) ⊡ L) ⊘ r
def Kp : Expr := K ⊡ (L ⊞ curvature r w ⊡ w ⊘ r ⊞ .inv r)
def z : Expr := ell .verticalVar
def v : Expr := .exp (r ⊡ z)
def v0 : Expr := .exp (r ⊡ L)
def F : Expr := K ⊡ (v ⊟ v0) ⊞ bead w ⊟ bead .verticalVar
def Ft : Expr := Kp ⊡ (v ⊟ v0) ⊞ K ⊡ (L ⊡ v0 ⊟ z ⊡ v)
def Fy : Expr :=
  let ex := Expr.exp (Q 3 ⊡ .verticalVar)
  K ⊡ r ⊡ v ⊡ (Q 1 ⊟ Q 3 ⊡ ex ⊘ (ex ⊞ Q 2)) ⊞
    Q 18 ⊡ .verticalVar ⊡ ex ⊘ ((ex ⊞ Q 2) ⊡ (ex ⊞ Q 2))

#print axioms F
#print axioms Ft
#print axioms Fy
end PlatypusV2.M4ActualGrid

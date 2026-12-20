module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.ConditionallyCompletePartialOrder.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FunProp

@[expose] public section
set_option warningAsError false
set_option linter.unusedSectionVars false
open BigOperators Matrix
open scoped Matrix ComplexOrder Interval

/-! Independent statement surface for the actual one-shot channels.
The three deliberate theorem holes are the only unproved declarations in this module.
All definitions and the elementary existence/positivity proofs are explicit. -/
namespace PlatypusV2.StableNumerals
theorem two : Nat.AtLeastTwo 2 := ⟨by decide⟩
theorem three : Nat.AtLeastTwo 3 := ⟨by decide⟩
theorem six : Nat.AtLeastTwo 6 := ⟨by decide⟩
theorem nine : Nat.AtLeastTwo 9 := ⟨by decide⟩
end PlatypusV2.StableNumerals

local notation "r2ₛ" => (@OfNat.ofNat ℝ 2 (@instOfNatAtLeastTwo ℝ 2 Real.instNatCast PlatypusV2.StableNumerals.two))
local notation "r3ₛ" => (@OfNat.ofNat ℝ 3 (@instOfNatAtLeastTwo ℝ 3 Real.instNatCast PlatypusV2.StableNumerals.three))
local notation "r6ₛ" => (@OfNat.ofNat ℝ 6 (@instOfNatAtLeastTwo ℝ 6 Real.instNatCast PlatypusV2.StableNumerals.six))
local notation "r9ₛ" => (@OfNat.ofNat ℝ 9 (@instOfNatAtLeastTwo ℝ 9 Real.instNatCast PlatypusV2.StableNumerals.nine))

namespace AllParameterPlatypus
open Matrix Finset
open scoped ComplexOrder

abbrev Input (n : ℕ) := Fin n → Fin 3
abbrev Receive (n : ℕ) := Fin n → Fin 3
abbrev Environment (n : ℕ) := Fin n → Fin 2
abbrev Density (n : ℕ) :=
  {ρ : Matrix (Input n) (Input n) ℂ // ρ.PosSemidef ∧ ρ.trace = 1}

noncomputable def amplitude (s : ℝ) (b : Fin 3) (e : Fin 2) (x : Fin 3) : ℂ :=
  if x = 0 then
    if b = 0 ∧ e = 0 then (Real.sqrt s : ℂ)
    else if b = 1 ∧ e = 1 then (Real.sqrt (1-s) : ℂ) else 0
  else if b = 2 ∧ ((x = 1 ∧ e = 0) ∨ (x = 2 ∧ e = 1)) then 1 else 0

noncomputable def tensorIsometry {n : ℕ} (s : Fin n → ℝ) :
    Matrix (Receive n × Environment n) (Input n) ℂ :=
  fun z x => ∏ i, amplitude (s i) (z.1 i) (z.2 i) (x i)

noncomputable def dilated {n : ℕ} (s : Fin n → ℝ) (ρ : Matrix (Input n) (Input n) ℂ) :
    Matrix (Receive n × Environment n) (Receive n × Environment n) ℂ :=
  tensorIsometry s * ρ * (tensorIsometry s)ᴴ

noncomputable def outputB {n : ℕ} (s : Fin n → ℝ) (ρ : Matrix (Input n) (Input n) ℂ) :
    Matrix (Receive n) (Receive n) ℂ :=
  ∑ e : Environment n, (dilated s ρ).submatrix (fun b => (b,e)) (fun b => (b,e))

noncomputable def outputE {n : ℕ} (s : Fin n → ℝ) (ρ : Matrix (Input n) (Input n) ℂ) :
    Matrix (Environment n) (Environment n) ℂ :=
  ∑ b : Receive n, (dilated s ρ).submatrix (fun e => (b,e)) (fun e => (b,e))

noncomputable def entropy {I : Type*} [Fintype I] [DecidableEq I] (M : Matrix I I ℂ) : ℝ := by
  classical
  exact if h : M.IsHermitian then -(∑ i, h.eigenvalues i * Real.log (h.eigenvalues i)) else 0

noncomputable def coherentNats {n : ℕ} (s : Fin n → ℝ) (ρ : Density n) : ℝ :=
  entropy (outputB s ρ.val) - entropy (outputE s ρ.val)

noncomputable def C (p : ℝ) : ℝ :=
  sSup ((fun x : ℝ => x+Real.exp (Real.binEntropy p)*(x^p*(1-x)^(1-p))) '' Set.Icc (1/2:ℝ) 1)

theorem max_coherent_information_nats {n : ℕ} (s : Fin n → ℝ)
    (hs : ∀ i, s i ∈ Set.Icc (0:ℝ) 1) :
    IsGreatest (Set.range (coherentNats s))
      (∑ i, Real.log (C (max (s i) (1-s i)))) := by
  sorry

end AllParameterPlatypus

namespace HeterogeneousPlatypus
open Set
noncomputable def beadPower (p r x : ℝ) : ℝ :=
  x ^ (p*r) * (1-x) ^ ((1-p)*r)
noncomputable def biasedObjective (p x : ℝ) : ℝ :=
  x+Real.exp (Real.binEntropy p)*beadPower p 1 x

noncomputable def scalarCapacityValue (p : ℝ) : ℝ :=
  sSup ((biasedObjective p) '' Icc (1/r2ₛ) 1)
end HeterogeneousPlatypus

namespace PlatypusV2.PlanePhysicalFlags
section Site
variable {P Q : Type*} [Fintype P] [Fintype Q] [DecidableEq P] [DecidableEq Q]

abbrev In (P : Type*) := Unit ⊕ P
abbrev Env (P Q : Type*) := P ⊕ Q
abbrev Recv (P Q : Type*) := Env P Q ⊕ Unit

/-- Physical Stinespring coefficients. The active basis vectors are in the
specified inside eigenspace. Arbitrary reset amplitudes are allowed here. -/
def amp (r : Env P Q → ℂ) (b : Recv P Q) (e : Env P Q) (a : In P) : ℂ :=
  match b,a with
  | Sum.inl f, Sum.inl _ => if f=e then r e else 0
  | Sum.inr _, Sum.inr p => if e=Sum.inl p then 1 else 0
  | _,_ => 0
end Site
section Tensor
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {P Q : I → Type*} [∀ i, Fintype (P i)] [∀ i, Fintype (Q i)]
variable [∀ i, DecidableEq (P i)] [∀ i, DecidableEq (Q i)]

abbrev Inputs (P : I → Type*) := (i : I) → In (P i)
abbrev Envs (P Q : I → Type*) := (i : I) → Env (P i) (Q i)
abbrev Recvs (P Q : I → Type*) := (i : I) → Recv (P i) (Q i)

def tensorAmp (r : ∀ i, Env (P i) (Q i) → ℂ)
    (b : Recvs P Q) (e : Envs P Q) (a : Inputs P) : ℂ :=
  ∏ i, amp (r i) (b i) (e i) (a i)

/-- Actual partial-trace coefficients of a product of the local Stinespring
maps; applies to arbitrary, not necessarily product, input matrices. -/
def tensorEnv (r : ∀ i, Env (P i) (Q i) → ℂ) (ρ : Matrix (Inputs P) (Inputs P) ℂ)
    (e f : Envs P Q) : ℂ :=
  ∑ b : Recvs P Q, ∑ a : Inputs P, ∑ a' : Inputs P,
    (tensorAmp r b e a * (starRingEnd ℂ) (tensorAmp r b f a')) * ρ a a'

def tensorV (r : ∀ i, Env (P i) (Q i) → ℂ) :
    Matrix (Recvs P Q × Envs P Q) (Inputs P) ℂ :=
  fun be a => tensorAmp r be.1 be.2 a

theorem tensorEnv_is_partial_trace (r : ∀ i, Env (P i) (Q i) → ℂ)
    (ρ : Matrix (Inputs P) (Inputs P) ℂ) (e f : Envs P Q) :
    tensorEnv r ρ e f =
      ∑ b : Recvs P Q, (tensorV r * ρ * (tensorV r)ᴴ) (b,e) (b,f) := by
  unfold tensorEnv
  apply Finset.sum_congr rfl
  intro b _
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,tensorV,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro a' _
  change _ * ((starRingEnd ℂ) _) * _ = _ * _ * ((starRingEnd ℂ) _)
  ring
end Tensor
end PlatypusV2.PlanePhysicalFlags

namespace PlatypusV2.PlanePhysicalReceiver
open PlanePhysicalFlags
section Tensor
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {P Q : I → Type*} [∀ i, Fintype (P i)] [∀ i, Fintype (Q i)]
variable [∀ i, DecidableEq (P i)] [∀ i, DecidableEq (Q i)]
def tensorRecv (r : ∀ i, Env (P i) (Q i) → ℂ) (ρ : Matrix (Inputs P) (Inputs P) ℂ)
    (b c : Recvs P Q) : ℂ :=
  ∑ e : Envs P Q, (tensorV r * ρ * (tensorV r)ᴴ) (b,e) (c,e)
end Tensor
end PlatypusV2.PlanePhysicalReceiver

namespace PlatypusV2.TriangleMatrixEntropy
variable {X : Type*} [Fintype X] [DecidableEq X]
noncomputable def entropy (M : Matrix X X ℂ) (hM : M.PosSemidef) : ℝ :=
  ∑ i, Real.negMulLog (hM.1.eigenvalues i)
end PlatypusV2.TriangleMatrixEntropy

namespace PlatypusV2.PlanePhysicalPinch
open PlanePhysicalFlags PlanePhysicalReceiver TriangleMatrixEntropy
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {P Q : I → Type*} [∀ i, Fintype (P i)] [∀ i, Fintype (Q i)]
variable [∀ i, DecidableEq (P i)] [∀ i, DecidableEq (Q i)]
theorem tensorRecv_psd (r : ∀ i, Env (P i) (Q i) → ℂ) {ρ : Matrix (Inputs P) (Inputs P) ℂ}
    (hρ : ρ.PosSemidef) : Matrix.PosSemidef (tensorRecv r ρ : Matrix (Recvs P Q) (Recvs P Q) ℂ) := by
  let M := tensorV r * ρ * (tensorV r)ᴴ
  have he : tensorRecv r ρ = ∑ e : Envs P Q, M.submatrix (·,e) (·,e) := by
    ext i j
    simp only [tensorRecv, Matrix.sum_apply, Matrix.submatrix_apply,M]
  rw [he]
  exact Matrix.posSemidef_sum _ (fun e _ => (hρ.mul_mul_conjTranspose_same (tensorV r)).submatrix (·,e))

theorem tensorEnv_psd (r : ∀ i, Env (P i) (Q i) → ℂ) {ρ : Matrix (Inputs P) (Inputs P) ℂ}
    (hρ : ρ.PosSemidef) : Matrix.PosSemidef (tensorEnv r ρ : Matrix (Envs P Q) (Envs P Q) ℂ) := by
  let M := tensorV r * ρ * (tensorV r)ᴴ
  have he : tensorEnv r ρ = ∑ b : Recvs P Q, M.submatrix (b,·) (b,·) := by
    ext i j
    simp only [tensorEnv_is_partial_trace, Matrix.sum_apply, Matrix.submatrix_apply,M]
  rw [he]
  exact Matrix.posSemidef_sum _ (fun b _ => (hρ.mul_mul_conjTranspose_same (tensorV r)).submatrix (b,·))

noncomputable def coherent (r : ∀ i, Env (P i) (Q i) → ℂ)
    (ρ : Matrix (Inputs P) (Inputs P) ℂ) (hρ : ρ.PosSemidef) : ℝ :=
  entropy (tensorRecv r ρ) (tensorRecv_psd r hρ) - entropy (tensorEnv r ρ) (tensorEnv_psd r hρ)
end PlatypusV2.PlanePhysicalPinch

namespace PlatypusV2.PlaneClassicalProduct
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {X : I → Type*} [∀ i, Fintype (X i)]

noncomputable def compound (p : ∀ i, X i → ℝ) (x : ∀ i, X i) := ∏ i, p i (x i)
end PlatypusV2.PlaneClassicalProduct

namespace PlatypusV2.PlaneProductAttainment
open PlanePhysicalFlags PlaneClassicalProduct
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {P Q : I → Type*} [∀ i, Fintype (P i)] [∀ i, Fintype (Q i)]
variable [∀ i, DecidableEq (P i)] [∀ i, DecidableEq (Q i)]

def inLaw (p : I → ℝ) (w : ∀ i, P i) (i : I) : In (P i) → ℝ
  | Sum.inl _ => p i
  | Sum.inr u => if u=w i then 1-p i else 0
noncomputable def alignedProduct (p : I → ℝ) (w : ∀ i, P i) :
    Matrix (Inputs P) (Inputs P) ℂ := diagonal (fun a => (compound (inLaw p w) a : ℂ))
theorem alignedProduct_psd (p : I → ℝ) (w : ∀ i, P i) (hp : ∀ i, p i ∈ Set.Icc 0 1) :
    (alignedProduct p w).PosSemidef := by
  apply Matrix.PosSemidef.diagonal
  intro a
  exact Complex.nonneg_iff.mpr ⟨Finset.prod_nonneg (fun i _ => by
    cases a i with
    | inl _ => exact (hp i).1
    | inr _ => simp only [inLaw]; split <;> linarith [(hp i).2]),rfl⟩
end PlatypusV2.PlaneProductAttainment

namespace PlatypusV2.M4NativeMixedPinch
open PlanePhysicalFlags PlanePhysicalPinch
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def nativeResetLog (p : ι → ℝ) (i : Option ι) : ℝ :=
  i.elim (Real.log 3) (fun j => Real.binEntropy (p j))

abbrev Site : Option ι → Type
  | none => Fin 3
  | some _ => Bool

instance (i : Option ι) : Fintype (Site i) := by
  cases i
  · exact inferInstanceAs (Fintype (Fin 3))
  · exact inferInstanceAs (Fintype Bool)
instance (i : Option ι) : DecidableEq (Site i) := by
  cases i
  · exact inferInstanceAs (DecidableEq (Fin 3))
  · exact inferInstanceAs (DecidableEq Bool)

noncomputable def siteProb (p : ι → ℝ) : ∀ i : Option ι, Site i → ℝ
  | none, _ => 1/3
  | some j, b => if b then 1-p j else p j

noncomputable def reset (p : ι → ℝ) : ∀ i : Option ι, Env (Site i) Empty → ℂ
  | i, .inl a => Real.sqrt (siteProb p i a)
  | _, .inr z => Empty.elim z

abbrev InMixed (ι : Type*) := Inputs (Site (ι := ι))
theorem leading_three_ne_zero : NeZero (3 : ℕ) := ⟨Nat.succ_ne_zero 2⟩

def leading (i : Option ι) : Site i :=
  Option.rec (motive := fun i => Site i) (@OfNat.ofNat (Fin 3) 0 (@Fin.instOfNat 3 leading_three_ne_zero 0)) (fun _ => false) i
abbrev MixedDensity (ι : Type*) [Fintype ι] [DecidableEq ι] :=
  {ρ : Matrix (InMixed ι) (InMixed ι) ℂ // ρ.PosSemidef ∧ ρ.trace=1}

/-- One-shot native mixed coherent information in nats. This supremum does
not posit or encode a coding theorem or a many-M4 additivity assertion. -/
noncomputable def mixedValue (p : ι → ℝ) :=
  sSup (Set.range fun ρ : MixedDensity ι => coherent (reset p) ρ.1 ρ.2.1)
end PlatypusV2.M4NativeMixedPinch

namespace PlatypusV2.M4ScalarMaximum
theorem exists_plastic_root : ∃ s : ℝ, 1 < s ∧ s < 2 ∧ s ^ 3 = s ^ 2 + 1 := by
  let f := fun s : ℝ => s^3 - s^2 - 1
  have hc : Continuous f := by dsimp [f]; fun_prop
  have h01 : (0 : ℝ) ∈ Set.Icc (f 1) (f 2) := by norm_num [f]
  obtain ⟨s, hs, hz⟩ := intermediate_value_Icc (show (1:ℝ) ≤ 2 by norm_num)
    hc.continuousOn h01
  change s^3 - s^2 - 1 = 0 at hz
  have hs1 : s ≠ 1 := by intro he; subst s; norm_num at hz
  have hs2 : s ≠ 2 := by intro he; subst s; norm_num at hz
  exact ⟨s, lt_of_le_of_ne hs.1 (Ne.symm hs1), lt_of_le_of_ne hs.2 hs2, by linarith⟩

end PlatypusV2.M4ScalarMaximum

namespace PlatypusV2.M4Cutoff
noncomputable def L (x : ℝ) : ℝ := x - Real.log (Real.exp (r3ₛ*x)+r2ₛ)
noncomputable def H (x : ℝ) : ℝ := Real.log (Real.exp (r3ₛ*x)+r2ₛ) - r3ₛ*x + r6ₛ*x/(Real.exp (r3ₛ*x)+r2ₛ)
end PlatypusV2.M4Cutoff

namespace PlatypusV2.M4ExplicitClock
open M4Cutoff
noncomputable def y (a t : ℝ) := a/(1-t)
noncomputable def q (a t : ℝ) := Real.exp (r3ₛ*y a t)
noncomputable def l (a t : ℝ) := Real.exp (-(1-t)*L (y a t))
noncomputable def b (a t : ℝ) := r2ₛ*(q a t-1)/(q a t+r2ₛ)
noncomputable def phi (a t : ℝ) := l a t*b a t/b a 0
noncomputable def w (a t : ℝ) := phi a t-l a t
noncomputable def correction (a t : ℝ) := r9ₛ*q a t*y a t/((1-t)*(q a t+r2ₛ)*(q a t-1))
noncomputable def c (a t : ℝ) := correction a t-H (y a t)
end PlatypusV2.M4ExplicitClock

namespace PlatypusV2.M4QutritProfile
open Set
noncomputable def cubeBead (x : ℝ) : ℝ := x * ((1-x)/r2ₛ)^2
noncomputable def ternaryEntropy (x : ℝ) : ℝ := Real.binEntropy x + (1-x)*Real.log r2ₛ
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
noncomputable def fQ (u : ℝ) : ℝ := ternaryEntropy (qutritCoord u)
end PlatypusV2.M4QutritProfile

namespace PlatypusV2.M4LiteralIntegralManuscriptCrosswalk
open Set M4ExplicitClock M4QutritProfile
noncomputable def texPayoff (a t u : ℝ) : ℝ :=
  (deriv (w a) t-c a t*w a t)*u^(1-t)-fQ u-c a t
noncomputable def texEnvelope (a t : ℝ) : ℝ :=
  sSup (texPayoff a t '' Icc (0:ℝ) (1/r3ₛ))
end PlatypusV2.M4LiteralIntegralManuscriptCrosswalk

namespace PlatypusV2.M4LiteralIntegralHeadline
open Set Finset Matrix PlanePhysicalFlags PlanePhysicalPinch PlaneProductAttainment M4LiteralIntegralManuscriptCrosswalk M4NativeMixedPinch
noncomputable def R0 : ℝ :=
  @Classical.choose ℝ (fun s => 1 < s ∧ s < r2ₛ ∧ s^3 = s^2 + 1)
    M4ScalarMaximum.exists_plastic_root
noncomputable def E : ℝ := ∫ t in 0..1, texEnvelope (Real.log R0) t

noncomputable def baseline {I : Type*} [Fintype I] (p : I → ℝ) : ℝ :=
  Real.log R0 + ∑ i, Real.log (HeterogeneousPlatypus.scalarCapacityValue (p i))

variable {I : Type*} [Fintype I] [DecidableEq I]
theorem platypus_v2_nearadd_manuscript_withProduct
    (p : I → ℝ) (hp : ∀ i, p i ∈ Icc (1/2:ℝ) 1) :
    baseline p ≤ mixedValue p ∧ mixedValue p ≤ baseline p + E ∧
    0 ≤ E ∧ E < (1561/1000000:ℝ) ∧ E/Real.log 2 < (113/50000:ℝ) ∧
    (∃ q : Option I → ℝ, ∃ hq : ∀ i, q i ∈ Set.Icc (0:ℝ) 1,
       (alignedProduct q leading).trace = 1 ∧
       coherent (reset p) (alignedProduct q leading) (alignedProduct_psd q leading hq) =
         baseline p) := by
  sorry

theorem platypus_v2_mixed_excess_lt_point002_bits
    (p : I → ℝ) (hp : ∀ i, p i ∈ Set.Icc (1/2:ℝ) 1) :
    (mixedValue p - baseline p) / Real.log 2 < (1:ℝ)/500 := by
  sorry
end PlatypusV2.M4LiteralIntegralHeadline

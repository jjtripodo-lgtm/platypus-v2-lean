module
public import PlatypusV2.PlaneFlagJoin

@[expose] public section

open BigOperators
namespace PlatypusV2.PlaneFlagIndex
open PlanePhysicalFlags PlaneFlagIdentification PlaneSectorDensity PlaneQubitCoordinate
open PlatypusSectorAverage PlaneLiftEntry
set_option linter.unusedSectionVars false
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {P Q : I → Type*} [∀ i, Fintype (P i)] [∀ i, Fintype (Q i)]
variable [∀ i, DecidableEq (P i)] [∀ i, DecidableEq (Q i)]

abbrev OutsideSite (y : I → Bool) := {i : I // y i = false}
abbrev OutBasis (Q : I → Type*) (y : I → Bool) := (i : OutsideSite y) → Q i.1
abbrev InBasis (y : I → Bool) := Spin (Finset.univ : Finset (ActiveSite y))

def joinBasis (q : ∀ i, P i ≃ Bool) (y : I → Bool)
    (u : InBasis y) (v : OutBasis Q y) : Envs P Q := fun i =>
  if hy : y i=true then
    Sum.inl ((q i).symm (u ⟨⟨i,hy⟩,Finset.mem_univ _⟩))
  else Sum.inr (v ⟨i,by cases h : y i <;> simp_all⟩)

theorem joinBasis_flag (q : ∀ i, P i ≃ Bool) (y : I → Bool) (u : InBasis y)
    (v : OutBasis Q y) : insideFlag (joinBasis q y u v) = y := by
  funext i
  cases h : y i <;> simp [insideFlag,joinBasis,h,outside]

def outsideCoord {A B : Type*} (x : Env A B) (hx : outside x=true) : B :=
  match x with
  | Sum.inl a => False.elim (by simp [outside] at hx)
  | Sum.inr b => b

theorem outsideCoord_inr {A B : Type*} (x : Env A B) (hx : outside x=true) :
    Sum.inr (outsideCoord x hx) = x := by
  cases x with
  | inl a => simp [outside] at hx
  | inr b => rfl

theorem outsideTrue {e : Envs P Q} {y : I → Bool} (h : insideFlag e=y) (i : OutsideSite y) :
    outside (e i.1)=true := by
  have hh := (congrFun h i.1).trans i.2
  simpa [insideFlag] using hh

def outSpin {y : I → Bool} (e : Envs P Q) (h : insideFlag e=y) : OutBasis Q y :=
  fun i => outsideCoord (e i.1) (outsideTrue h i)

theorem physSpin_joinBasis (q : ∀ i, P i ≃ Bool) (y : I → Bool) (u : InBasis y)
    (v : OutBasis Q y) : physSpin q y (joinBasis q y u v) (joinBasis_flag q y u v) = u := by
  funext i
  have h := i.1.2
  have hj : joinBasis q y u v i.1.1 = Sum.inl ((q i.1.1).symm (u i)) := by
    simp [joinBasis,h]
  have hh := (insideCoord_inl (joinBasis q y u v i.1.1) (outsideFalse (joinBasis_flag q y u v) i.1)).trans hj
  change q i.1.1 (insideCoord (joinBasis q y u v i.1.1) _) = u i
  rw [Sum.inl.inj hh]
  exact (q i.1.1).apply_symm_apply _

theorem outSpin_joinBasis (q : ∀ i, P i ≃ Bool) (y : I → Bool) (u : InBasis y)
    (v : OutBasis Q y) : outSpin (joinBasis q y u v) (joinBasis_flag q y u v) = v := by
  funext i
  have h := i.2
  have hj : joinBasis q y u v i.1 = Sum.inr (v i) := by simp [joinBasis,h]
  have hh := outsideCoord_inr (joinBasis q y u v i.1) (outsideTrue (joinBasis_flag q y u v) i)
  exact Sum.inr.inj (hh.trans hj)

def flagFiberEquiv (q : ∀ i, P i ≃ Bool) (y : I → Bool) :
    InBasis y × OutBasis Q y ≃ {e : Envs P Q // insideFlag e=y} where
  toFun uv := ⟨joinBasis q y uv.1 uv.2,joinBasis_flag q y uv.1 uv.2⟩
  invFun e := (physSpin q y e.1 e.2, outSpin e.1 e.2)
  left_inv uv := Prod.ext (physSpin_joinBasis q y uv.1 uv.2) (outSpin_joinBasis q y uv.1 uv.2)
  right_inv e := by
    apply Subtype.ext
    funext i
    change joinBasis q y (physSpin q y e.1 e.2) (outSpin e.1 e.2) i = e.1 i
    by_cases hi : y i=true
    · simp only [joinBasis,hi,dite_true,physSpin,Equiv.symm_apply_apply]
      exact insideCoord_inl _ _
    · simp only [joinBasis,hi,outSpin]
      exact outsideCoord_inr _ _

def flagGlobalEquiv (q : ∀ i, P i ≃ Bool) :
    (Σ y : I → Bool, InBasis y × OutBasis Q y) ≃ Envs P Q :=
  (Equiv.sigmaCongrRight (flagFiberEquiv q)).trans (Equiv.sigmaFiberEquiv insideFlag)

@[simp] theorem flagGlobalEquiv_apply (q : ∀ i, P i ≃ Bool) (y : I → Bool)
    (u : InBasis y) (v : OutBasis Q y) :
    flagGlobalEquiv q ⟨y,u,v⟩ = joinBasis q y u v := rfl

#print axioms flagGlobalEquiv
end PlatypusV2.PlaneFlagIndex

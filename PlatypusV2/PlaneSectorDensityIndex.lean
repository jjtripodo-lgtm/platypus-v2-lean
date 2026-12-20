module
public import PlatypusV2.PlanePhysicalFlags
public import Mathlib.LinearAlgebra.Matrix.Trace

@[expose] public section

open Matrix BigOperators
open scoped ComplexOrder
namespace PlatypusV2.PlaneSectorDensity
open PlanePhysicalFlags
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {P : I → Type*} [∀ i, Fintype (P i)] [∀ i, DecidableEq (P i)]

abbrev ActiveSite (z : I → Bool) := {i : I // z i = true}
abbrev SectorIndex (P : I → Type*) (z : I → Bool) := (i : ActiveSite z) → P i
abbrev Fiber (P : I → Type*) (z : I → Bool) := {a : Inputs P // activity a = z}

def encode (z : I → Bool) (v : SectorIndex P z) : Inputs P :=
  fun i => if h : z i=true then Sum.inr (v ⟨i,h⟩) else Sum.inl ()

omit [Fintype I] [DecidableEq I] [(i : I) → Fintype (P i)] [(i : I) → DecidableEq (P i)] in
theorem encode_activity (z : I → Bool) (v : SectorIndex P z) : activity (encode z v) = z := by
  funext i
  cases h : z i <;> simp [activity,encode,active,h]

def fromActive {T : Type*} (a : In T) (h : active a=true) : T :=
  match a with
  | Sum.inl _ => False.elim (by simp [active] at h)
  | Sum.inr v => v

private theorem fromActive_eq {T : Type*} (a : In T) (h : active a=true) (v : T)
    (hv : a=Sum.inr v) : fromActive a h = v := by
  subst a
  rfl

def decode (z : I → Bool) (a : Fiber P z) : SectorIndex P z :=
  fun i => fromActive (a.1 i) (by
    have h := congrFun a.2 i.1
    exact h.trans i.2)

def sectorEquiv (z : I → Bool) : SectorIndex P z ≃ Fiber P z where
  toFun v := ⟨encode z v, encode_activity z v⟩
  invFun a := decode z a
  left_inv v := by
    funext i
    apply fromActive_eq
    simp [encode,i.2]
  right_inv a := by
    apply Subtype.ext
    funext i
    have hh := congrFun a.2 i
    change active (a.1 i) = z i at hh
    cases ha : a.1 i with
    | inl u => cases u; simp [encode,ha,← hh,active]
    | inr v =>
      have hi : z i = true := hh.symm.trans (by rw [ha]; rfl)
      simp only [encode,hi,dite_true]
      congr 1
      exact fromActive_eq _ _ _ ha

def restricted (z : I → Bool) (ρ : Matrix (Inputs P) (Inputs P) ℂ) :
    Matrix (SectorIndex P z) (SectorIndex P z) ℂ := ρ.submatrix (encode z) (encode z)

omit [(i : I) → DecidableEq (P i)] in
theorem restricted_trace (z : I → Bool) (ρ : Matrix (Inputs P) (Inputs P) ℂ) :
    (restricted z ρ).trace = ∑ a : Inputs P, if activity a=z then ρ a a else 0 := by
  classical
  unfold Matrix.trace
  calc
    _ = ∑ a : Fiber P z, ρ a.1 a.1 := (Equiv.sum_comp (sectorEquiv z) _)
    _ = _ := by
      rw [← Finset.sum_filter]
      exact (Finset.sum_subtype (Finset.univ.filter (fun a : Inputs P => activity a=z))
        (fun x => Finset.mem_filter_univ x) (fun a => ρ a a)).symm

#print axioms sectorEquiv
#print axioms restricted_trace
end PlatypusV2.PlaneSectorDensity

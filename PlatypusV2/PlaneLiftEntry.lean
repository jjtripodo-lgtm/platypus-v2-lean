module
public import PlatypusV2.PlaneSectorRecovery

@[expose] public section

open BigOperators
namespace PlatypusV2.PlaneLiftEntry
open PlanePhysicalFlags PlaneFlagIdentification PlaneOutsideFactor PlaneSectorDensity PlaneSectorRecovery
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {P Q : I → Type*} [∀ i, Fintype (P i)] [∀ i, DecidableEq (P i)] [∀ i, DecidableEq (Q i)]

def insideCoord {A B : Type*} (x : Env A B) (hx : outside x = false) : A :=
  match x with
  | Sum.inl a => a
  | Sum.inr _ => False.elim (by simp [outside] at hx)

theorem insideCoord_inl {A B : Type*} (x : Env A B) (hx : outside x = false) :
    Sum.inl (insideCoord x hx) = x := by
  cases x with
  | inl a => rfl
  | inr b => simp [outside] at hx

def selection (z : I → Bool) (e : Envs P Q)
    (h : ∀ i, z i = true → outside (e i)=false) : SectorIndex P z :=
  fun i => insideCoord (e i.1) (h i.1 i.2)

def idleFactor (t : ∀ i, Env (P i) (Q i) → ℂ) (z : I → Bool)
    (e f : Envs P Q) (i : I) : ℂ :=
  if z i || outside (e i) then 1 else if e i=f i then t i (e i) else 0

def selectFactor (z : I → Bool) (u w : SectorIndex P z) (i : I) : ℂ :=
  if h : z i = true then (if u ⟨i,h⟩=w ⟨i,h⟩ then 1 else 0) else 1

omit [Fintype I] [DecidableEq I] [(i : I) → Fintype (P i)] in
theorem insideEntry_selection (t : ∀ i, Env (P i) (Q i) → ℂ) (z : I → Bool)
    (e f : Envs P Q) (he : ∀ i, z i=true → outside (e i)=false)
    (hf : ∀ i, z i=true → outside (f i)=false) (u v : SectorIndex P z) (i : I) :
    insideEntry (t i) (e i) (f i) (encode z u i) (encode z v i) =
      idleFactor t z e f i * selectFactor z u (selection z e he) i *
        selectFactor z v (selection z f hf) i := by
  by_cases hz : z i = true
  · have heq := insideCoord_inl (e i) (he i hz)
    have hfq := insideCoord_inl (f i) (hf i hz)
    simp only [insideEntry,he i hz,Bool.false_eq_true,ite_false,encode,hz,dite_true,
      idleFactor,Bool.true_or,ite_true,selectFactor,selection, one_mul,component]
    conv_lhs => rw [←heq,←hfq]
    simp only [Sum.inl.injEq]
    simp only [show insideCoord (e i) (he i hz) = u ⟨i,hz⟩ ↔ u ⟨i,hz⟩ = insideCoord (e i) (he i hz) from eq_comm,
      show insideCoord (f i) (hf i hz) = v ⟨i,hz⟩ ↔ v ⟨i,hz⟩ = insideCoord (f i) (hf i hz) from eq_comm]
    by_cases h1 : u ⟨i,hz⟩ = insideCoord (e i) (he i hz) <;>
      by_cases h2 : v ⟨i,hz⟩ = insideCoord (f i) (hf i hz) <;> simp [h1,h2]
  · simp only [encode,hz,selectFactor,insideEntry,active,idleFactor,component]
    cases hi : outside (e i) <;> simp_all

omit [DecidableEq I] [(i : I) → Fintype (P i)] [(i : I) → DecidableEq (Q i)] in
theorem selectFactor_prod (z : I → Bool) (u w : SectorIndex P z) :
    (∏ i, selectFactor z u w i) = if u=w then 1 else 0 := by
  classical
  by_cases h : u=w
  · subst w
    simp [selectFactor]
  · have hh : ∃ i : ActiveSite z, u i ≠ w i := by
      by_contra! hc
      exact h (funext hc)
    obtain ⟨i,hi⟩ := hh
    have hz := Finset.prod_eq_zero (f := selectFactor z u w) (Finset.mem_univ i.1)
      (show selectFactor z u w i.1 = 0 by simp [selectFactor,i.2,hi])
    simp [hz,h]

/-- In a feasible sector, the actual induced inside operator is exactly the
active block entry times the inactive reset factors. All entanglement
within active sites is carried by the untouched matrix entry A(u,v). -/
theorem liftedSector_exact_entry (t : ∀ i, Env (P i) (Q i) → ℂ) (z : I → Bool)
    (A : Matrix (SectorIndex P z) (SectorIndex P z) ℂ)
    (e f : Envs P Q) (he : ∀ i, z i=true → outside (e i)=false)
    (hf : ∀ i, z i=true → outside (f i)=false) :
    liftedSector t z A e f =
      (∏ i, idleFactor t z e f i) * A (selection z e he) (selection z f hf) := by
  classical
  unfold liftedSector
  simp_rw [insideEntry_selection t z e f he hf,Finset.prod_mul_distrib,selectFactor_prod,
    mul_ite, mul_one,mul_zero, ite_mul, zero_mul]
  simp

#print axioms liftedSector_exact_entry
end PlatypusV2.PlaneLiftEntry

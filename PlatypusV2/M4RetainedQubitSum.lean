module
public import PlatypusV2.M4RetainedQubitActual

@[expose] public section

namespace PlatypusV2.M4RetainedQubitSum
open Matrix HeterogeneousPlatypus PlatypusGibbsDensity
open PlatypusConcreteBudget PlatypusSurvivingBlocks PlatypusTwoSiteTransport
open PlatypusV2.M4PhysicalConditionals PlatypusV2.M4RemovedActual
open PlatypusV2.M4RetainedQubitActual PlatypusV2.M4PhysicalSurvival
open scoped ComplexOrder
variable {κ σ : Type*} [Fintype κ] [DecidableEq κ] [Fintype σ] [DecidableEq σ]

theorem conditional_ref_reindex (e : σ ≃ κ)
    (ρ : Matrix (κ × Fin 2) (κ × Fin 2) ℂ) (v : Bloch) :
    let E := e.prodCongr (Equiv.refl (Fin 2))
    conditional (ρ.submatrix E E) v = (conditional ρ v).submatrix e e := by
  dsimp only
  let E := e.prodCongr (Equiv.refl (Fin 2))
  have hc (b : Fin 2) : embedColumn (κ := σ) v b = (embedColumn (κ := κ) v b).submatrix E e := by
    ext i j
    simp [embedColumn,E,e.injective.eq_iff]
  have hct (b : Fin 2) : (embedColumn (κ := σ) v b)ᴴ =
      ((embedColumn (κ := κ) v b)ᴴ).submatrix e E := by rw [hc]; rfl
  unfold conditional
  dsimp only
  rw [hct 0,hct 1,hc 0,hc 1]
  dsimp [E]
  let Q := e.prodCongr (Equiv.refl (Fin 2))
  have hmul (b : Fin 2) :=
    (submatrix_mul_equiv ((embedColumn (κ := κ) v b)ᴴ) ρ e Q Q)
  rw [hmul 0,hmul 1]
  rw [submatrix_mul_equiv _ _ e Q e,submatrix_mul_equiv _ _ e Q e]
  rfl

theorem normalizedConditional_ref_reindex (e : σ ≃ κ)
    (ρ : Matrix (κ × Fin 2) (κ × Fin 2) ℂ) (v : Bloch) :
    let E := e.prodCongr (Equiv.refl (Fin 2))
    normalizedConditional (ρ.submatrix E E) v = (normalizedConditional ρ v).submatrix e e := by
  dsimp only
  unfold normalizedConditional
  rw [conditional_ref_reindex,trace_reindex]
  rfl

theorem born_ref_reindex (e : σ ≃ κ)
    (ρ : Matrix (κ × Fin 2) (κ × Fin 2) ℂ) (v : Bloch) :
    let E := e.prodCongr (Equiv.refl (Fin 2))
    ((ρ.submatrix E E) * liftProjector v).trace.re = (ρ * liftProjector v).trace.re := by
  dsimp only
  let E := e.prodCongr (Equiv.refl (Fin 2))
  have hE : liftProjector (κ := σ) v = (liftProjector (κ := κ) v).submatrix E E := by
    ext i j
    simp [liftProjector,E,e.injective.eq_iff]
  rw [hE,submatrix_mul_equiv,trace_reindex]

variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]

noncomputable def selectQubit (e : (α × Bool) ≃ κ)
    (ρ : Matrix (κ × Fin 2) (κ × Fin 2) ℂ) : Matrix ((α × Bool) × Fin 2) ((α × Bool) × Fin 2) ℂ :=
  let E := e.prodCongr (Equiv.refl (Fin 2))
  ρ.submatrix E E

omit [Fintype κ] [DecidableEq κ] [Fintype α] [DecidableEq α] [Nonempty α] in
theorem selectQubit_pd (e : (α × Bool) ≃ κ)
    {ρ : Matrix (κ × Fin 2) (κ × Fin 2) ℂ} (hρ : ρ.PosDef) : (selectQubit e ρ).PosDef :=
  hρ.submatrix (e.prodCongr (Equiv.refl (Fin 2))).injective

theorem selected_qubit_survival [Nonempty κ] (e : (α × Bool) ≃ κ)
    {ρ : Matrix (κ × Fin 2) (κ × Fin 2) ℂ} (hρ : ρ.PosDef)
    (v : Bloch) (hv : ‖v‖=1) (hplus : (ρ * liftProjector v).trace.re = 1/2)
    (hminus : (ρ * liftProjector (-v)).trace.re = 1/2) {p : ℝ} (hp : 0<p) (hp1 : p<1) :
    retainedQubitScore p (selectQubit_pd e hρ) ≤
      (biasedGeom p ((normalizedConditional_posDef hρ v).submatrix e.injective) +
       biasedGeom p ((normalizedConditional_posDef hρ (-v)).submatrix e.injective))/2 := by
  have h₀ := born_ref_reindex e ρ v
  have h₁ := born_ref_reindex e ρ (-v)
  change (selectQubit e ρ * liftProjector v).trace.re = _ at h₀
  change (selectQubit e ρ * liftProjector (-v)).trace.re = _ at h₁
  have h := physical_retained_qubit_survival (selectQubit_pd e hρ) v hv
    (h₀.trans hplus) (h₁.trans hminus) hp hp1
  have he (u : Bloch) : normalizedConditional (selectQubit e ρ) u =
      (normalizedConditional ρ u).submatrix e e := normalizedConditional_ref_reindex e ρ u
  rwa [biasedGeom_congr p _ ((normalizedConditional_posDef hρ v).submatrix e.injective) (he v),
    biasedGeom_congr p _ ((normalizedConditional_posDef hρ (-v)).submatrix e.injective) (he (-v))] at h

noncomputable def biasedCost (p g : ℝ) : ℝ := by
  classical
  exact if h : ∃ x ∈ Set.Icc p 1, beadPower p 1 x = g then Real.binEntropy h.choose else 0

theorem biasedCost_preimage_eq {p g x : ℝ} (hp : 1/2 ≤ p) (hp1 : p < 1)
    (hx : x ∈ Set.Icc p 1) (hg : beadPower p 1 x = g) :
    biasedCost p g = Real.binEntropy x := by
  classical
  let h : ∃ x ∈ Set.Icc p 1, beadPower p 1 x = g := ⟨x,hx,hg⟩
  unfold biasedCost
  rw [dite_eq_left h]
  have he : h.choose = x := by
    apply (biasedBead_strictAntiOn hp hp1).injOn h.choose_spec.1 hx
    have hc := h.choose_spec.2.trans hg.symm
    simpa only [beadPower,mul_one] using hc
  rw [he]

theorem actual_bead_preimage {A : Matrix (α × Bool) (α × Bool) ℂ} (hA : A.PosDef)
    (ht : A.trace = 1) {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    ∃ x ∈ Set.Icc p 1, beadPower p 1 x = biasedGeom p hA := by
  have h : biasedGeom p hA ∈ Set.Icc 0 (p^p*(1-p)^(1-p)) :=
    ⟨(z_positive _).le, biased_gibbs_domain hA ht hp hp1⟩
  have he := bead_eq_exp_neg_entropy hp hp1
  simp only [beadPower,mul_one] at he
  rw [he] at h
  exact bead_preimage hp hp1 h

theorem selected_qubit_cost_survival [Nonempty κ] (e : (α × Bool) ≃ κ)
    {ρ : Matrix (κ × Fin 2) (κ × Fin 2) ℂ} (hρ : ρ.PosDef) (ht : ρ.trace = 1)
    (v : Bloch) (hv : ‖v‖=1) (hplus : (ρ * liftProjector v).trace.re = 1/2)
    (hminus : (ρ * liftProjector (-v)).trace.re = 1/2) {p : ℝ} (hp : 1/2≤p) (hp1 : p<1) :
    biasedCost p (retainedQubitScore p (selectQubit_pd e hρ)) ≤
      (biasedCost p (biasedGeom p ((normalizedConditional_posDef hρ v).submatrix e.injective)) +
       biasedCost p (biasedGeom p ((normalizedConditional_posDef hρ (-v)).submatrix e.injective)))/2 := by
  have hp0 : 0 < p := by linarith
  let E := e.prodCongr (Equiv.refl (Fin 2))
  let F := (Equiv.refl (α × Bool)).prodCongr fixedLabels
  let M := inResetBasis (selectQubit e ρ)
  have hTr : (M.submatrix swapSites swapSites).trace = 1 :=
    (trace_reindex M swapSites).trans ((trace_reindex _ F).trans ((trace_reindex ρ E).trans ht))
  have ht₀ := (trace_reindex (normalizedConditional ρ v) e).trans (normalizedConditional_trace hρ v)
  have ht₁ := (trace_reindex (normalizedConditional ρ (-v)) e).trans (normalizedConditional_trace hρ (-v))
  obtain ⟨x,hx,hX⟩ := actual_bead_preimage ((inResetBasis_posDef (selectQubit_pd e hρ)).submatrix
    swapSites.injective) hTr hp0 hp1
  obtain ⟨a,ha,hA⟩ := actual_bead_preimage ((normalizedConditional_posDef hρ v).submatrix
    e.injective) ht₀ hp0 hp1
  obtain ⟨b,hb,hB⟩ := actual_bead_preimage ((normalizedConditional_posDef hρ (-v)).submatrix
    e.injective) ht₁ hp0 hp1
  change beadPower p 1 x = retainedQubitScore p (selectQubit_pd e hρ) at hX
  rw [biasedCost_preimage_eq hp hp1 hx hX,biasedCost_preimage_eq hp hp1 ha hA,
    biasedCost_preimage_eq hp hp1 hb hB]
  apply bead_entropy_jensen_mono hp hp1 ha hb hx
  rw [hX,hA,hB]
  exact selected_qubit_survival e hρ v hv hplus hminus hp0 hp1

theorem retained_qubit_sum_actual [Nonempty κ] {J : Type*} [Fintype J]
    (e : J → ((α × Bool) ≃ κ)) (p : J → ℝ) (hp : ∀ j, 1/2 ≤ p j) (hp1 : ∀ j, p j < 1)
    {ρ : Matrix (κ × Fin 2) (κ × Fin 2) ℂ} (hρ : ρ.PosDef) (ht : ρ.trace = 1)
    (v : Bloch) (hv : ‖v‖=1) (hplus : (ρ * liftProjector v).trace.re = 1/2)
    (hminus : (ρ * liftProjector (-v)).trace.re = 1/2) :
    (∑ j, biasedCost (p j) (retainedQubitScore (p j) (selectQubit_pd (e j) hρ))) ≤
      ((∑ j, biasedCost (p j)
        (biasedGeom (p j) ((normalizedConditional_posDef hρ v).submatrix (e j).injective))) +
       (∑ j, biasedCost (p j)
        (biasedGeom (p j) ((normalizedConditional_posDef hρ (-v)).submatrix (e j).injective))))/2 := by
  classical
  rw [← Finset.sum_add_distrib,Finset.sum_div]
  exact Finset.sum_le_sum (fun j _ => selected_qubit_cost_survival (e j) hρ ht v hv hplus hminus
    (hp j) (hp1 j))

open PlatypusTraceExpVariational PlatypusV2.M4PhysicalGibbs PlatypusV2.M4QutritProfile

theorem physical_qutrit_entropy_induction_step
    {ι J : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype J]
    (e : J → ((α × Bool) ≃ (ι × Fin 3))) (p : J → ℝ)
    (hp : ∀ j, 1/2 ≤ p j) (hp1 : ∀ j, p j < 1)
    {ρ : Raw ι} (hρ : ρ.PosDef) (ht : ρ.trace = 1)
    {p₀ : ℝ} (hp₀ : 1/2 ≤ p₀) (hp₀' : p₀ < 1)
    (induction : ∀ v : Bloch, ‖v‖ = 1 → inner ℝ (marginalBloch ρ) v = 0 →
      fQ (physicalGibbs (normalizedConditional ρ v)) +
        (∑ j, biasedCost (p j)
          (biasedGeom (p j) ((normalizedConditional_posDef hρ v).submatrix (e j).injective))) ≤
        matEntropy (normalizedConditional_posDef hρ v).isHermitian) :
    biasedCost p₀ (biasedGeom p₀ (inResetBasis_posDef hρ)) +
      fQ (physicalGibbs (ρ.submatrix swapAxis swapAxis)) +
        (∑ j, biasedCost (p j) (retainedQubitScore (p j) (selectQubit_pd (e j) hρ))) ≤
      matEntropy hρ.isHermitian := by
  classical
  let rest := fun v : Bloch => ∑ j, biasedCost (p j)
    (biasedGeom (p j) ((normalizedConditional_posDef hρ v).submatrix (e j).injective))
  let g := ∑ j, biasedCost (p j) (retainedQubitScore (p j) (selectQubit_pd (e j) hρ))
  have hRest (v : Bloch) (hv : ‖v‖ = 1) (hu : inner ℝ (marginalBloch ρ) v = 0) :
      g ≤ (rest v + rest (-v))/2 := by
    have hplus : (ρ * liftProjector v).trace.re = 1/2 := by
      have h := born_bloch_linear ρ v
      rw [ht,Complex.one_re,hu,add_zero] at h
      linarith
    have hminus : (ρ * liftProjector (-v)).trace.re = 1/2 := by
      have h := born_bloch_linear ρ (-v)
      rw [ht,Complex.one_re,inner_neg_right,hu,neg_zero,add_zero] at h
      linarith
    exact retained_qubit_sum_actual e p hp hp1 hρ ht v hv hplus hminus
  obtain ⟨x,hx,he,hent⟩ := retained_qutrit_entropy_step_actual_removed hρ ht hp₀ hp₀'
    fQ_monotone g rest hRest induction
  rw [biasedCost_preimage_eq hp₀ hp₀' hx he]
  exact hent

#print axioms physical_qutrit_entropy_induction_step
#print axioms retained_qubit_sum_actual
#print axioms selected_qubit_survival
end PlatypusV2.M4RetainedQubitSum

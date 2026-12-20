module
public import PlatypusV2.M4LiteralIntegralManuscriptCrosswalk
public import Mathlib.Topology.Order.Compact

/-! Compact polynomial graph for the printed closed-coordinate maximum.
No continuity theorem for the Lean choice-defined inverse profile is
needed. The graph includes (u,x)=(0,1), and optimizes the continuous
expression on that compact graph. -/
@[expose] public section
namespace PlatypusV2.M4LiteralAttainment
open Set M4QutritProfile M4ExplicitClock
open M4LiteralIntegralManuscriptCrosswalk M4LiteralIntegralActualEnvelope

noncomputable def beadGraph : Set (ℝ × ℝ) :=
  (Icc (0:ℝ) (1/3) ×ˢ Icc (1/3:ℝ) 1) ∩
    {p | cubeBead p.2 = p.1^3}

theorem beadGraph_compact : IsCompact beadGraph := by
  have hpol : Continuous cubeBead := by unfold cubeBead; fun_prop
  have hpow : Continuous (fun p : ℝ × ℝ => p.1^3) := continuous_fst.pow 3
  have hclosed : IsClosed {p : ℝ × ℝ | cubeBead p.2 = p.1^3} :=
    isClosed_eq (hpol.comp continuous_snd) hpow
  exact (isCompact_Icc.prod isCompact_Icc).inter_right hclosed

theorem beadGraph_nonempty : beadGraph.Nonempty := by
  refine ⟨(0,1),?_⟩
  norm_num [beadGraph,cubeBead]

private theorem graph_of_u {u : ℝ} (hu : u ∈ Icc (0:ℝ) (1/3)) :
    (u,qutritCoord u) ∈ beadGraph := by
  refine ⟨⟨hu,qutritCoord_range u⟩,?_⟩
  change cubeBead (qutritCoord u) = u^3
  rw [qutritCoord_eq]
  unfold clampCube
  rw [min_eq_right (by nlinarith [pow_le_pow_left₀ hu.1 hu.2 3]),
    max_eq_right (pow_nonneg hu.1 _)]

noncomputable def graphPayoff (a t : ℝ) (p : ℝ × ℝ) : ℝ :=
  (deriv (w a) t-c a t*w a t)*p.1^(1-t)-ternaryEntropy p.2-c a t

theorem graphPayoff_continuous (a t : ℝ) (ht : t < 1) :
    Continuous (graphPayoff a t) := by
  apply continuous_iff_continuousAt.2
  intro p
  have hp : ContinuousAt (fun q : ℝ × ℝ => q.1^(1-t)) p :=
    (Real.continuousAt_rpow_const p.1 (1-t) (.inr (sub_pos.mpr ht).le)).comp
      continuousAt_fst
  have hH : Continuous ternaryEntropy :=
    Real.binEntropy_continuous.add ((continuous_const.sub continuous_id).mul continuous_const)
  exact ((hp.const_mul _).sub (hH.continuousAt.comp continuousAt_snd)).sub
    continuousAt_const

theorem graphPayoff_eq (a t : ℝ) {p : ℝ × ℝ} (hp : p ∈ beadGraph) :
    graphPayoff a t p = texPayoff a t p.1 := by
  change p ∈ (Icc (0:ℝ) (1/3) ×ˢ Icc (1/3:ℝ) 1) ∩
    {q : ℝ × ℝ | cubeBead q.2 = q.1^3} at hp
  have h := fQ_physical_profile hp.1.1 hp.1.2 hp.2
  simp only [graphPayoff,texPayoff,h]

theorem payoff_image_compact (a t : ℝ) (ht : t < 1) :
    IsCompact (texPayoff a t '' Icc (0:ℝ) (1/3)) := by
  have he : graphPayoff a t '' beadGraph = texPayoff a t '' Icc (0:ℝ) (1/3) := by
    ext z
    constructor
    · rintro ⟨p,hp,rfl⟩
      exact ⟨p.1,hp.1.1,(graphPayoff_eq a t hp).symm⟩
    · rintro ⟨u,hu,rfl⟩
      have hgraph := graph_of_u hu
      exact ⟨(u,qutritCoord u),hgraph,graphPayoff_eq a t hgraph⟩
  rw [← he]
  exact beadGraph_compact.image (graphPayoff_continuous a t ht)

theorem texPayoff_attains (a t : ℝ) (ht : t < 1) :
    ∃ u ∈ Icc (0:ℝ) (1/3), texPayoff a t u = texEnvelope a t ∧
      ∀ v ∈ Icc (0:ℝ) (1/3), texPayoff a t v ≤ texPayoff a t u := by
  let S := texPayoff a t '' Icc (0:ℝ) (1/3)
  have hne : S.Nonempty := ⟨texPayoff a t 0,⟨0,by norm_num,rfl⟩⟩
  obtain ⟨z,hz⟩ := (payoff_image_compact a t ht).exists_isGreatest hne
  have hbd : BddAbove S := ⟨z,hz.2⟩
  have hsup : sSup S = z := le_antisymm (csSup_le hne hz.2) (le_csSup hbd hz.1)
  obtain ⟨u,hu,heu⟩ := hz.1
  refine ⟨u,hu,heu.trans hsup.symm,?_⟩
  intro v hv
  exact (hz.2 (show texPayoff a t v ∈ S from ⟨v,hv,rfl⟩)).trans heu.ge

theorem printed_max_eq_actual (a t : ℝ) (ha : 0 < a) (ht : t < 1) :
    ∃ u ∈ Icc (0:ℝ) (1/3), texPayoff a t u = actualEnvelope a t ∧
      ∀ v ∈ Icc (0:ℝ) (1/3), texPayoff a t v ≤ texPayoff a t u := by
  obtain ⟨u,hu,he,hm⟩ := texPayoff_attains a t ht
  exact ⟨u,hu,he.trans (texEnvelope_eq_actual ha ht),hm⟩

#print axioms beadGraph_compact
#print axioms payoff_image_compact
#print axioms texPayoff_attains
#print axioms printed_max_eq_actual
end PlatypusV2.M4LiteralAttainment

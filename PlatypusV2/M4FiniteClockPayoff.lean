module
public import PlatypusV2.M4ExplicitClock
public import PlatypusV2.M4ReferenceSlope
public import PlatypusV2.M4ExplicitClockEndpoint
public import PlatypusV2.M4MixedThermalBound

public import PlatypusV2.M4ClockPayoff
public import PlatypusV2.M4FiniteMixedThermalBound

@[expose] public section

namespace PlatypusV2.M4ExplicitClock
open M4Cutoff Set Filter M4QutritProfile M4FiniteMixedThermalBound
open scoped Topology
noncomputable def plasticFiniteClock {s : ℝ} (hs : 1 < s) (he : s^3=s^2+1)
    (eps J : ℝ → ℝ) (B : ℝ)
    (hcap : ∀ t ∈ Ioo (0:ℝ) 1, ∀ z ≥ 0, M4ActualGrid.F.real t z (Real.log s) ≤ eps t)
    (heps : ∀ t ∈ Ioo (0:ℝ) 1, 0 ≤ eps t)
    (K : Finset ℝ) (hJcont : ContinuousOn J (Ioo (0:ℝ) 1))
    (hJ : ∀ t ∈ Ioo (0:ℝ) 1, t ∉ K → HasDerivAt J (eps t) t)
    (hJl : Tendsto J (𝓝[>] (0:ℝ)) (𝓝 0))
    (hJr : Tendsto J (𝓝[<] (1:ℝ)) (𝓝 B)) : ExceptionalClock := by
  let a := Real.log s
  have ha : 0 < a := Real.log_pos hs
  have hb0 := bPos a 0 ha (by norm_num)
  have hends := plastic_endpoints hs he
  refine ⟨w a,phi a,(fun t => c a t*phi a t+H (y a t)*l a t), c a,eps,J,
    (s^2+3)/s,s^2+3,B,?_,?_,?_,?_,?_,heps,K,hJcont,hJ,hends.1,hends.2.1,
    hends.2.2.1,hends.2.2.2,?_,by positivity,hJl,hJr⟩
  · exact fun t ht => wDer a t ha ht.2
  · intro t ht
    have hh := bMono a ha ht.1.le ht.2
    unfold w phi
    apply sub_nonneg.mpr
    apply (le_div_iff₀ hb0).2
    exact mul_le_mul_of_nonneg_left hh (lPos a t).le
  · exact fun t ht => phiDer a t ha ht.2
  · exact fun t ht => div_pos (mul_pos (lPos a t) (bPos a t ha ht.2)) hb0
  · intro t ht g hg
    obtain ⟨z,hz,hgz,hfz⟩ := physical_qutrit_coordinate hg
    have hh := slope_eq_payoff ha ht.2 hg.1 hgz hfz
    linarith [hcap t ht z hz]
  · exact div_pos (by positivity) (by linarith)

open Matrix HeterogeneousPlatypus PlatypusTraceExpVariational M4MixedFlowData

theorem plastic_finite_mixed_matrix_bound
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {s : ℝ} (hs : 1 < s) (he : s^3=s^2+1)
    (eps J : ℝ → ℝ) (B : ℝ)
    (hcap : ∀ t ∈ Ioo (0:ℝ) 1, ∀ z ≥ 0, M4ActualGrid.F.real t z (Real.log s) ≤ eps t)
    (heps : ∀ t ∈ Ioo (0:ℝ) 1, 0 ≤ eps t)
    (K : Finset ℝ) (hJcont : ContinuousOn J (Ioo (0:ℝ) 1))
    (hJ : ∀ t ∈ Ioo (0:ℝ) 1, t ∉ K → HasDerivAt J (eps t) t)
    (hJl : Tendsto J (𝓝[>] (0:ℝ)) (𝓝 0))
    (hJr : Tendsto J (𝓝[<] (1:ℝ)) (𝓝 B))
    (p d : ι → ℝ) {H : Matrix (Full ι) (Full ι) ℂ} (hH : H.IsHermitian)
    (hp : ∀ i, p i ∈ Ico (1/2) 1) (hd : ∀ i, 0 < d i) :
    ∃ x : ι → ℝ, (∀ i, x i ∈ Ioo (p i) 1) ∧
      (∀ i u, u ∈ Icc (0:ℝ) 1 →
        u+d i*beadPower (p i) 1 u ≤ x i+d i*beadPower (p i) 1 (x i)) ∧
      (∑ S : Finset (Option ι), (∏ i ∈ Finset.univ \ S, i.elim 3 d) *
        mixedThermalOne p hH S) ≤
        Real.exp B * (matExp hH).trace.re * s *
          ∏ i, (x i+d i*beadPower (p i) 1 (x i)) := by
  have hh := mixed_weighted_matrix_tensor_bound
    (plasticFiniteClock hs he eps J B hcap heps K hJcont hJ hJl hJr) p d hH hp hd
  change ∃ x : ι → ℝ, _ ∧ _ ∧ _ ≤ Real.exp B * (matExp hH).trace.re *
    ((s^2+3)/((s^2+3)/s)) * _ at hh
  rwa [show (s^2+3)/((s^2+3)/s)=s by
    field_simp [show s ≠ 0 by linarith,show s^2+3 ≠ 0 by positivity]] at hh

#print axioms plastic_finite_mixed_matrix_bound
#print axioms plasticFiniteClock
end PlatypusV2.M4ExplicitClock

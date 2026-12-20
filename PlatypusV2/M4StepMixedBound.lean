module
public import PlatypusV2.M4FiniteClockPayoff
public import PlatypusV2.M4StepPrimitive

@[expose] public section

namespace PlatypusV2.M4ExplicitClock
open M4SlackClock M4MixedFlowData Matrix HeterogeneousPlatypus PlatypusTraceExpVariational Set Finset
open scoped Topology

theorem plastic_step_mixed_matrix_bound
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {s : ℝ} (hs : 1 < s) (he : s^3=s^2+1)
    (u v c : κ → ℝ) (hu : ∀ i, 0 ≤ u i)
    (huv : ∀ i, u i ≤ v i) (hv : ∀ i, v i ≤ 1) (hc : ∀ i, 0 ≤ c i)
    (hcap : ∀ t ∈ Ioo (0:ℝ) 1, ∀ z ≥ 0,
      M4ActualGrid.F.real t z (Real.log s) ≤ stepRate u v c t)
    (p d : ι → ℝ) {H : Matrix (Full ι) (Full ι) ℂ} (hH : H.IsHermitian)
    (hp : ∀ i, p i ∈ Set.Ico (1/2) 1) (hd : ∀ i, 0 < d i) :
    ∃ x : ι → ℝ, (∀ i, x i ∈ Ioo (p i) 1) ∧
      (∀ i t, t ∈ Icc (0:ℝ) 1 →
        t+d i*beadPower (p i) 1 t ≤ x i+d i*beadPower (p i) 1 (x i)) ∧
      (∑ S : Finset (Option ι), (∏ i ∈ Finset.univ \ S, i.elim 3 d) *
        mixedThermalOne p hH S) ≤
        Real.exp (∑ i, c i*(v i-u i)) * (matExp hH).trace.re * s *
          ∏ i, (x i+d i*beadPower (p i) 1 (x i)) := by
  let K := Finset.univ.image u ∪ Finset.univ.image v
  have hJ (t : ℝ) (htK : t ∉ K) :
      HasDerivAt (stepPrimitive u v c) (stepRate u v c t) t := by
    apply stepPrimitive_derivative
    · intro i hi
      apply htK
      apply Finset.mem_union_left
      exact mem_image.mpr ⟨i,mem_univ _,hi.symm⟩
    · intro i hi
      apply htK
      apply Finset.mem_union_right
      exact mem_image.mpr ⟨i,mem_univ _,hi.symm⟩
  have hends := stepPrimitive_limit u v c hu huv hv
  exact plastic_finite_mixed_matrix_bound hs he _ _ _ hcap
    (fun t _ => stepRate_nonnegative u v c huv hc t) K
    (stepPrimitive_continuous u v c).continuousOn (fun t _ => hJ t)
    hends.1 hends.2 p d hH hp hd

#print axioms plastic_step_mixed_matrix_bound
end PlatypusV2.M4ExplicitClock

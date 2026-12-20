module
public import PlatypusV2.M4MixedFlowData
public import PlatypusV2.M4FiniteSlackClock

@[expose] public section

namespace PlatypusV2.M4FiniteMixedThermalBound
open Finset Set Filter Matrix HeterogeneousPlatypus PlatypusTraceExpVariational
open PlatypusV2.M4MixedFlowData PlatypusV2.M4SlackClock PlatypusV2.M4QutritProfile
open PlatypusV2.M4RetainedQubitSum
open scoped Topology
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Precisely the exceptional scalar inputs, with all qubit clocks
calibrated internally. The numerical bound on B is not assumed proved. -/
structure ExceptionalClock where
  w : ℝ → ℝ
  φ : ℝ → ℝ
  dw : ℝ → ℝ
  c : ℝ → ℝ
  eps : ℝ → ℝ
  J : ℝ → ℝ
  φ₀ : ℝ
  φ₁ : ℝ
  B : ℝ
  wDer : ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt w (dw t) t
  wNonneg : ∀ t ∈ Ioo (0:ℝ) 1, 0 ≤ w t
  φDer : ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt φ (c t*φ t) t
  φPos : ∀ t ∈ Ioo (0:ℝ) 1, 0 < φ t
  slope : ∀ t ∈ Ioo (0:ℝ) 1, ∀ g ∈ Set.Ioc (0:ℝ) (1/3),
    (dw t-c t*w t)*g^(1-t) - fQ g ≤ c t + eps t
  epsNonneg : ∀ t ∈ Ioo (0:ℝ) 1, 0 ≤ eps t
  K : Finset ℝ
  Jcont : ContinuousOn J (Ioo (0:ℝ) 1)
  JDer : ∀ t ∈ Ioo (0:ℝ) 1, t ∉ K → HasDerivAt J (eps t) t
  wLeft : Tendsto w (𝓝[>] (0:ℝ)) (𝓝 0)
  wRight : Tendsto w (𝓝[<] (1:ℝ)) (𝓝 3)
  φLeft : Tendsto φ (𝓝[>] (0:ℝ)) (𝓝 φ₀)
  φRight : Tendsto φ (𝓝[<] (1:ℝ)) (𝓝 φ₁)
  φLeftPos : 0 < φ₀
  φRightPos : 0 < φ₁
  JLeft : Tendsto J (𝓝[>] (0:ℝ)) (𝓝 0)
  JRight : Tendsto J (𝓝[<] (1:ℝ)) (𝓝 B)

theorem mixed_weighted_matrix_tensor_bound
    (clock : ExceptionalClock) (p d : ι → ℝ)
    {H : Matrix (Full ι) (Full ι) ℂ} (hH : H.IsHermitian)
    (hp : ∀ i, p i ∈ Set.Ico (1/2) 1) (hd : ∀ i, 0 < d i) :
    ∃ x : ι → ℝ, (∀ i, x i ∈ Ioo (p i) 1) ∧
      (∀ i u, u ∈ Set.Icc (0:ℝ) 1 →
        u+d i*beadPower (p i) 1 u ≤ x i+d i*beadPower (p i) 1 (x i)) ∧
      (∑ S : Finset (Option ι), (∏ i ∈ Finset.univ \ S, i.elim 3 d) *
        mixedThermalOne p hH S) ≤
      Real.exp clock.B * (matExp hH).trace.re *
        (clock.φ₁/clock.φ₀) * ∏ i, (x i+d i*beadPower (p i) 1 (x i)) := by
  obtain ⟨a,ha,hpa,he⟩ : ∃ a : ι → ℝ, (∀ i, 0<a i) ∧
      (∀ i, p i < scalarClockX (a i) 0) ∧ (∀ i, endpointW (p i) (a i) = d i) := by
    choose a ha hpa he using fun i => prescribed_clock_weight (hp i).1 (hp i).2 (hd i)
    exact ⟨a,ha,hpa,he⟩
  let x i := scalarClockX (a i) 0
  refine ⟨x,fun i => ⟨hpa i,(scalarClockX_pos_lt_one _ _).2⟩,?_,?_⟩
  · intro i u hu
    rw [← he i]
    exact calibrated_clock_maximizes (hp i).1 (hpa i) hu.1 hu.2
  let w : Option ι → ℝ → ℝ := fun i => i.elim clock.w (fun j => biasedW (p j) (a j))
  let φ : Option ι → ℝ → ℝ := fun i => i.elim clock.φ (fun j => biasedD (p j) (a j))
  let dw : Option ι → ℝ → ℝ := fun i => i.elim clock.dw (fun j => biasedDW (p j) (a j))
  let c : Option ι → ℝ → ℝ := fun i => i.elim clock.c (fun j => biasedC (p j) (a j))
  let φ₀ : Option ι → ℝ := fun i => i.elim clock.φ₀ (fun j => biasedD (p j) (a j) 0)
  let φ₁ : Option ι → ℝ := fun i => i.elim clock.φ₁ (fun j => endpointD (p j) (a j))
  have ready (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) (i : ι) :=
    biasedClock_ready (hp i).1 (ha i).le (hpa i) (t := t) ht
  have h := single_defect_finite_clock_endpoint (none : Option ι) w φ dw c
    (mixedThermal p hH) (mixedEntropy p hH) (fun S i t => (mixedGeom p hH S i t)^(1-t))
    (mixedCost p hH) clock.eps clock.J (fun i => i.elim 3 d) φ₀ φ₁
    (mixedThermalZero p hH) (mixedThermalOne p hH) clock.B
    (fun t ht i => by cases i with | none => exact clock.wDer t ht | some i => exact (ready t ht i).2.2.1)
    (fun t ht i => by cases i with | none => exact clock.wNonneg t ht | some i => exact (ready t ht i).1)
    (fun t ht i => by cases i with | none => exact clock.φDer t ht | some i => exact (ready t ht i).2.2.2.1)
    (fun t ht i => by cases i with | none => exact clock.φPos t ht | some i => exact (ready t ht i).2.1)
    (fun _ ht S => mixedThermal_derivative p hH S ht.2)
    (fun t _ S => (mixedThermal_pos p hH S t).le)
    (fun t _ S i hi => mixedThermal_pair p hH S hi t)
    (fun t _ S => mixedEntropy_budget p hH (fun i => (hp i).1) (fun i => (hp i).2) S t)
    ?_ clock.epsNonneg clock.K clock.Jcont clock.JDer ?_ ?_ ?_ ?_ ?_ ?_
    (mixedThermal_zero p hH) (mixedThermal_one p hH) clock.JLeft clock.JRight
  · rw [mixedThermalZero_univ] at h
    rw [Fintype.prod_option] at h
    have he' (i : ι) : φ₁ (some i)/φ₀ (some i) = x i+d i*beadPower (p i) 1 (x i) := by
      change endpointD (p i) (a i) / biasedD (p i) (a i) 0 = _
      rw [← he i]
      exact (biasedClock_endpoint_normalization (hpa i)).1
    simp_rw [he'] at h
    simpa only [φ₁,φ₀,Option.elim_none,mul_assoc] using h
  · intro t ht S i hi
    cases i with
    | none =>
      exact clock.slope t ht _ (mixedGeom_qutrit_domain p hH S t)
    | some i =>
      obtain ⟨y,hy,hgy⟩ := mixedGeom_qubit_preimage p hH S hi
        (show 0<p i by linarith [(hp i).1]) (hp i).2 t
      have hcost := biasedCost_preimage_eq (hp i).1 (hp i).2 hy hgy
      have hs := (ready t ht i).2.2.2.2 (mixedGeom p hH S (some i) t) y hy hgy
      simp only [mixedCost,w,dw,c,Option.elim_some,Option.some_ne_none,ite_false,add_zero]
      rwa [hcost]
  · intro i
    cases i with
    | none => exact clock.wLeft
    | some i => exact (biasedClock_zero_limits (hpa i)).2
  · intro i
    cases i with
    | none => exact clock.wRight
    | some i =>
      change Tendsto (biasedW (p i) (a i)) _ (𝓝 (d i))
      rw [← he i]
      exact (biasedClock_right_limits (ha i) (hpa i)).2
  · intro i
    cases i with
    | none => exact clock.φLeft
    | some i => exact (biasedClock_zero_limits (hpa i)).1
  · intro i
    cases i with
    | none => exact clock.φRight
    | some i => exact (biasedClock_right_limits (ha i) (hpa i)).1
  · intro i
    cases i with
    | none => exact clock.φLeftPos
    | some i =>
      change 0 < biasedD (p i) (a i) 0
      rw [(biasedClock_at_zero (hpa i)).2]
      exact div_pos (Real.exp_pos _) (scalarClockX_pos_lt_one _ _).1
  · intro i
    cases i with
    | none => exact clock.φRightPos
    | some i => exact endpointD_pos (hpa i)

#print axioms mixed_weighted_matrix_tensor_bound
end PlatypusV2.M4FiniteMixedThermalBound

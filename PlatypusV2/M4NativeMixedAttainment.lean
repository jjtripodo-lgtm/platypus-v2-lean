module
public import PlatypusV2.M4NativeMixedEndpoint
public import PlatypusV2.PlaneProductAttainment
public import PlatypusV2.M4QutritCoordinate

@[expose] public section

namespace PlatypusV2.M4NativeMixedPinch
open Matrix Finset PlanePhysicalFlags PlanePhysicalPinch PlaneReceiverEntropy
open PlaneProductAttainment PlaneEntropyChain HeterogeneousPlatypus
open scoped ComplexOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem leading_three_ne_zero : NeZero (3 : ℕ) := ⟨Nat.succ_ne_zero 2⟩

def leading (i : Option ι) : Site i :=
  Option.rec (motive := fun i => Site i) (@OfNat.ofNat (Fin 3) 0 (@Fin.instOfNat 3 leading_three_ne_zero 0)) (fun _ => false) i

noncomputable def idleFrom (m : Option ι → ℝ) (i : Option ι) := 1-m i

omit [Fintype ι] [DecidableEq ι] in
theorem native_b_site_score (p : ι → ℝ) (hp : ∀ i, p i ∈ Set.Icc (0:ℝ) 1)
    (m : Option ι → ℝ) (j : ι) :
    shannon (recvLaw (reset p) (idleFrom m) (some j)) -
      shannon (envLaw (reset p) (idleFrom m) leading (some j)) =
    probabilityEntropy (localReceiverMass (p j) (m (some j))) -
      probabilityEntropy (localEnvironmentMass (p j) (m (some j))) := by
  let q := p j
  let x := m (some j)
  have hR : shannon (recvLaw (reset p) (idleFrom m) (some j)) =
      Real.negMulLog ((1-x)*q) + Real.negMulLog ((1-x)*(1-q)) + Real.negMulLog x := by
    unfold shannon
    rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
    simp only [Fintype.sum_empty,add_zero,Fintype.sum_unique,recvLaw,resetProb_eq p hp]
    change (∑ b : Bool, Real.negMulLog ((1-x)*siteProb p (some j) b)) +
      Real.negMulLog (1-(1-x)) = _
    simp [siteProb,q,add_comm]
  have hE : shannon (envLaw (reset p) (idleFrom m) leading (some j)) =
      Real.negMulLog (q+(1-q)*x) + Real.negMulLog ((1-q)*(1-x)) := by
    unfold shannon
    rw [Fintype.sum_sum_type]
    simp only [Fintype.sum_empty,add_zero,envLaw,resetProb_eq p hp]
    change (∑ b : Bool, Real.negMulLog ((1-x)*siteProb p (some j) b +
      (if (Sum.inl b : Env (Site (some j)) Empty)=Sum.inl (leading (some j)) then 1-(1-x) else 0))) = _
    simp only [siteProb,leading,Sum.inl.injEq]
    simp only [Fintype.sum_bool, Bool.false_eq_true, ite_false, ite_true, Bool.true_eq_false,
      add_zero, sub_sub_cancel, eq_self]
    rw [add_comm]
    dsimp [q]
    congr 1 <;> congr 1 <;> ring
  rw [hR,hE]
  simp [probabilityEntropy,localReceiverMass,localEnvironmentMass,Fin.sum_univ_succ,
    Real.negMulLog_eq_neg,q,x]
  ring

omit [Fintype ι] [DecidableEq ι] in
theorem native_q_site_score (p : ι → ℝ) (hp : ∀ i, p i ∈ Set.Icc (0:ℝ) 1)
    (m : Option ι → ℝ) (hm : m none < 1) :
    shannon (recvLaw (reset p) (idleFrom m) none) -
      shannon (envLaw (reset p) (idleFrom m) leading none) =
    M4ScalarMaximum.pureCoherent (m none) := by
  let x := m none
  let t := (1-x)/3
  have hR : shannon (recvLaw (reset p) (idleFrom m) none) =
      3*Real.negMulLog t + Real.negMulLog x := by
    unfold shannon
    rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
    simp only [Fintype.sum_empty,add_zero,Fintype.sum_unique,recvLaw,resetProb_eq p hp]
    change (∑ j : Fin 3, Real.negMulLog ((1-x)*siteProb p none j)) +
      Real.negMulLog (1-(1-x)) = _
    simp [siteProb,t]
    ring_nf
  have hE : shannon (envLaw (reset p) (idleFrom m) leading none) =
      Real.negMulLog ((1+2*x)/3) + 2*Real.negMulLog t := by
    unfold shannon
    rw [Fintype.sum_sum_type]
    simp only [Fintype.sum_empty,add_zero,envLaw,resetProb_eq p hp]
    change (∑ j : Fin 3, Real.negMulLog ((1-x)*siteProb p none j +
      (if (Sum.inl j : Env (Site (none : Option ι)) Empty)=Sum.inl (leading (none : Option ι))
        then 1-(1-x) else 0))) = _
    rw [Fin.sum_univ_three]
    simp only [siteProb,leading,Sum.inl.injEq,show (1:Fin 3) ≠ 0 by decide,ite_false,ite_true,
      eq_self,add_zero,sub_sub_cancel,show (2:Fin 3) ≠ 0 by decide]
    have h1 : (1-x)*(1/3)+x=(1+2*x)/3 := by ring
    rw [h1]
    unfold t
    rw [show (1-x)*(1/3) = (1-x)/3 by ring]
    ring
  have hlog : 3*Real.negMulLog t = Real.negMulLog (1-x)+(1-x)*Real.log 3 := by
    simp only [show t=(1-x)/3 by rfl,Real.negMulLog_def]
    rw [Real.log_div (sub_pos.mpr (show x < 1 from hm)).ne' (by norm_num : (3:ℝ) ≠ 0)]
    ring
  rw [hR,hE,hlog]
  simp only [M4ScalarMaximum.pureCoherent,M4ScalarMaximum.H,Real.negMulLog_def,x,t]
  ring

theorem native_mixed_product_attainment {s : ℝ} (hs : 1 < s) (he : s^3=s^2+1)
    (p : ι → ℝ) (hp : ∀ i, p i ∈ Set.Icc (1/2:ℝ) 1) :
    ∃ ρ : Matrix (InMixed ι) (InMixed ι) ℂ, ∃ hρ : ρ.PosSemidef,
      ρ.trace=1 ∧ coherent (reset p) ρ hρ =
        Real.log s + ∑ i, Real.log (scalarCapacityValue (p i)) := by
  obtain ⟨mQ,hmQ,hMQ,_,hattQ⟩ := M4ScalarMaximum.pure_coherent_attainment hs he
  choose mB hmB hattB using fun i => scalar_site_attainment_closed (hp i)
  let m (i : Option ι) := i.elim mQ mB
  have hdom (i : Option ι) : idleFrom m i ∈ Set.Icc (0:ℝ) 1 := by
    cases i with
    | none => exact ⟨by change 0 ≤ 1-mQ; linarith,by change 1-mQ ≤ 1; linarith⟩
    | some j => exact ⟨by change 0 ≤ 1-mB j; linarith [(hmB j).2],
        by change 1-mB j ≤ 1; linarith [(hmB j).1]⟩
  have hp' (i) : p i ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith [(hp i).1],(hp i).2⟩
  refine ⟨alignedProduct (idleFrom m) leading,alignedProduct_psd _ _ hdom,
    alignedProduct_trace _ _,?_⟩
  rw [product_coherent_score _ _ _ hdom (reset_normalized p hp'),Fintype.sum_option,
    native_q_site_score p hp' m hMQ,show m none = mQ by rfl,hattQ]
  congr 1
  apply sum_congr rfl
  intro j _
  rw [native_b_site_score p hp' m j]
  exact hattB j

#print axioms native_mixed_product_attainment
end PlatypusV2.M4NativeMixedPinch

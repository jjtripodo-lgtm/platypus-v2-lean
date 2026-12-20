module
public import PlatypusV2.M4NativeMixedEnvironment

@[expose] public section

namespace PlatypusV2.M4NativeMixedPinch
open Finset Matrix PlanePhysicalFlags
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
theorem mixed_site_gram (p : ι → ℝ) (hp : ∀ j, p j ∈ Set.Icc (0:ℝ) 1)
    (i : Option ι) (a a' : In (Site i)) :
    (∑ b : Recv (Site i) Empty, ∑ e : Env (Site i) Empty,
        star (amp (reset p i) b e a)*amp (reset p i) b e a') =
      if a = a' then (1:ℂ) else 0 := by
  have hsum : (∑ b : Recv (Site i) Empty, ∑ e : Env (Site i) Empty,
      star (amp (reset p i) b e a)*amp (reset p i) b e a') =
      ∑ e, localEnv (reset p i) e e a' a := by
    rw [Finset.sum_comm]
    simp only [localEnv,starRingEnd_apply,mul_comm]
  rw [hsum,Fintype.sum_sum_type]
  simp only [Fintype.sum_empty,add_zero,localEnv_native p hp i]
  cases a with
  | inl u =>
    cases u
    cases a' with
    | inl v =>
      cases v
      simp only [ite_true]
      have hn := reset_normalized p hp i
      rw [Fintype.sum_sum_type] at hn
      rw [← Complex.ofReal_sum]
      exact_mod_cast (show (∑ a : Site i, siteProb p i a) = 1 by
        simpa only [Fintype.sum_empty,add_zero,resetProb_eq p hp] using hn)
    | inr _ => simp
  | inr x =>
    cases a' with
    | inl _ => simp
    | inr y =>
      by_cases h : x=y
      · subst y; simp
      · simp [h,Ne.symm h,ite_and]

theorem mixed_tensor_isometry (p : ι → ℝ) (hp : ∀ j, p j ∈ Set.Icc (0:ℝ) 1) :
    (tensorV (reset p))ᴴ * tensorV (reset p) = (1 : Matrix (InMixed ι) (InMixed ι) ℂ) := by
  ext x y
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,tensorV,Matrix.one_apply,Fintype.sum_prod_type]
  change (∑ b : Recvs Site (fun _ => Empty), ∑ e : Envs Site (fun _ => Empty),
    star (tensorAmp (reset p) b e x)*tensorAmp (reset p) b e y) = if x=y then 1 else 0
  simp only [tensorAmp,star_prod,← Finset.prod_mul_distrib]
  have he (b : Recvs Site (fun _ => Empty)) :
      (∑ e : Envs Site (fun _ => Empty), ∏ k,
        star (amp (reset p k) (b k) (e k) (x k))*amp (reset p k) (b k) (e k) (y k)) =
        ∏ k, ∑ e : Env (Site k) Empty,
          star (amp (reset p k) (b k) e (x k))*amp (reset p k) (b k) e (y k) := by
    symm
    apply Fintype.prod_sum
  simp_rw [he]
  have hb :
      (∑ b : Recvs Site (fun _ => Empty), ∏ k, ∑ e : Env (Site k) Empty,
        star (amp (reset p k) (b k) e (x k))*amp (reset p k) (b k) e (y k)) =
        ∏ k, ∑ b : Recv (Site k) Empty, ∑ e : Env (Site k) Empty,
          star (amp (reset p k) b e (x k))*amp (reset p k) b e (y k) := by
    symm
    apply Fintype.prod_sum
  rw [hb]
  simp_rw [mixed_site_gram p hp]
  by_cases h : x=y
  · subst y
    simp
  · rw [ite_eq_right h]
    obtain ⟨k,hk⟩ := Function.ne_iff.mp h
    exact prod_eq_zero (mem_univ k) (ite_eq_right hk)

#print axioms mixed_tensor_isometry
end PlatypusV2.M4NativeMixedPinch

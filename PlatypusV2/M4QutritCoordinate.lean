module
public import PlatypusV2.M4ScalarMaximum
public import Mathlib.Tactic.GCongr

@[expose] public section
namespace PlatypusV2.M4ScalarMaximum

noncomputable def bead (x : ℝ) : ℝ := (x * ((1-x)/2)^2) ^ (1/3 : ℝ)
noncomputable def xCoord (r : ℝ) : ℝ := r^3 / (r^3+2)

private theorem cube_root_identity {x : ℝ} (hx : 0 ≤ x) :
    (x ^ (1/3 : ℝ))^3 = x := by
  simpa only [one_div, Nat.cast_ofNat] using Real.rpow_inv_natCast_pow hx
    (show (3:ℕ) ≠ 0 by decide)

theorem qutrit_coordinate {x : ℝ} (hx : 1/3 ≤ x) (hx1 : x < 1) :
    ∃ r : ℝ, 1 ≤ r ∧ x = xCoord r ∧ bead x = r/(r^3+2) := by
  have hx0 : 0 ≤ x := by linarith
  have hd : 0 < 1 - x := by linarith
  have hbase : 1 ≤ 2*x/(1-x) := (le_div_iff₀ hd).2 (by linarith)
  let r := (2*x/(1-x)) ^ (1/3 : ℝ)
  have hr : 1 ≤ r := Real.one_le_rpow hbase (by norm_num)
  have hr0 : 0 ≤ r := by linarith
  have hrc : r^3 = 2*x/(1-x) := cube_root_identity (by linarith)
  have hrd : 0 < r^3+2 := by positivity
  refine ⟨r, hr, ?_, ?_⟩
  · apply (eq_div_iff hrd.ne').2
    rw [hrc]
    field_simp [hd.ne']
    ring
  · have hb : 0 ≤ x*((1-x)/2)^2 := by positivity
    have heq : (bead x)^3 = (r/(r^3+2))^3 := by
      rw [show (bead x)^3 = x*((1-x)/2)^2 from cube_root_identity hb]
      simp only [div_pow, hrc]
      field_simp [hd.ne']
      ring
    apply (pow_left_inj₀ (by unfold bead; positivity) (by positivity) (by decide : (3 : ℕ) ≠ 0)).mp
    exact heq

theorem qutrit_profile {s : ℝ} (hs₀ : 1 < s) (hs : s^3 = s^2+1)
    {x : ℝ} (hx : 1/3 ≤ x) (hx1 : x ≤ 1) :
    x + 3*bead x ≤ s ∧ (x + 3*bead x = s ↔ x = xCoord s) := by
  have hsnon : 0 ≤ s := by linarith
  have hsd : 0 < s^3+2 := by positivity
  have hxs : xCoord s < 1 := (div_lt_one hsd).2 (by linarith)
  rcases hx1.lt_or_eq with h | rfl
  · obtain ⟨r, hr, hxr, hb⟩ := qutrit_coordinate hx h
    have h0 : x + 3*bead x = profile r := by rw [hb, hxr]; unfold profile xCoord; ring
    rw [h0]
    obtain ⟨hmax, heq⟩ := profile_maximum_at_plastic_root hs₀ hs hr
    refine ⟨hmax, heq.trans ⟨fun hh => by simpa [hh] using hxr, ?_⟩⟩
    intro hh
    have hh' : xCoord r = xCoord s := hxr.symm.trans hh
    have hrnon : 0 ≤ r := by linarith
    have hrd : 0 < r^3+2 := by positivity
    unfold xCoord at hh'
    have hp := (div_eq_div_iff hrd.ne' hsd.ne').mp hh'
    have ht : r^3 = s^3 := by linarith [show r^3*(s^3+2)-s^3*(r^3+2)=2*(r^3-s^3) by ring]
    exact (pow_left_inj₀ hrnon hsnon (by decide : (3 : ℕ) ≠ 0)).mp ht
  · have hb : bead 1 = 0 := by
      unfold bead
      norm_num [Real.zero_rpow (show (1/3:ℝ) ≠ 0 by norm_num)]
    simp [hb, hs₀.le, hs₀.ne, hxs.ne']

#print axioms qutrit_coordinate
#print axioms qutrit_profile

noncomputable def H (m : ℝ) : ℝ :=
  -(m * Real.log m) - (1-m) * Real.log (1-m)

noncomputable def pureCoherent (m : ℝ) : ℝ :=
  H m + (1-m)*Real.log 3 +
    ((1+2*m)/3)*Real.log ((1+2*m)/3) +
    2 * ((1-m)/3) * Real.log ((1-m)/3)

theorem binary_gibbs {m a b : ℝ} (hm : 0 < m) (hm' : m < 1)
    (ha : 0 < a) (hb : 0 < b) :
    H m + m * Real.log a + (1-m) * Real.log b ≤ Real.log (a+b) := by
  have hsum : 0 < a+b := by positivity
  have h1 : 0 < 1-m := by linarith
  have hden₁ : 0 < m*(a+b) := by positivity
  have hden₂ : 0 < (1-m)*(a+b) := by positivity
  have hfirst := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (div_pos ha hden₁)) hm.le
  have hsecond := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (div_pos hb hden₂)) h1.le
  rw [Real.log_div ha.ne' hden₁.ne', Real.log_mul hm.ne' hsum.ne'] at hfirst
  rw [Real.log_div hb.ne' hden₂.ne', Real.log_mul h1.ne' hsum.ne'] at hsecond
  have hfrac₁ : m*(a/(m*(a+b))-1) = a/(a+b)-m := by
    field_simp [hm.ne', hsum.ne']
  have hfrac₂ : (1-m)*(b/((1-m)*(a+b))-1) = b/(a+b)-(1-m) := by
    field_simp [h1.ne', hsum.ne']
  rw [hfrac₁] at hfirst
  rw [hfrac₂] at hsecond
  have hz : a/(a+b)+b/(a+b)=1 := by rw [←add_div, div_self hsum.ne']
  unfold H
  linarith [hfirst, hsecond, hz]

theorem pure_coherent_gibbs_form {m : ℝ} (hm : 0 < m) (hm' : m < 1) :
    let x := (1+2*m)/3
    pureCoherent m = H m + m*Real.log x + (1-m)*Real.log (3*bead x) := by
  simp only
  let x := (1+2*m)/3
  let t := (1-m)/3
  have hx : 0 < x := by dsimp [x]; linarith
  have ht : 0 < t := by dsimp [t]; linarith
  have hxt : (1-x)/2 = t := by dsimp [x,t]; ring
  have hb : bead x = (x*t^2)^(1/3:ℝ) := by unfold bead; rw [hxt]
  have hbase : 0 < x*t^2 := by positivity
  have hbpos : 0 < bead x := by rw [hb]; positivity
  have hlog : Real.log (3*bead x) =
      Real.log 3 + (1/3:ℝ)*(Real.log x+2*Real.log t) := by
    rw [Real.log_mul (by norm_num : (3:ℝ) ≠ 0) hbpos.ne', hb,
      Real.log_rpow hbase, Real.log_mul hx.ne' (pow_ne_zero _ ht.ne'), Real.log_pow]
    norm_num
  change H m + (1-m)*Real.log 3 + x*Real.log x + 2*t*Real.log t = _
  rw [hlog]
  dsimp [x,t]
  ring

theorem pure_coherent_upper {s m : ℝ} (hs : 1 < s) (hpoly : s^3 = s^2+1)
    (hm : 0 ≤ m) (hm' : m ≤ 1) : pureCoherent m ≤ Real.log s := by
  have hls : 0 ≤ Real.log s := Real.log_nonneg hs.le
  rcases hm.eq_or_lt with hr | hr
  · subst m
    simp [pureCoherent, H, show (1:ℝ)/3 = 3⁻¹ by ring, Real.log_inv]
    linarith
  rcases hm'.lt_or_eq with hr' | hr'
  · let x := (1+2*m)/3
    have hx : 0 < x := by dsimp [x]; linarith
    have hx1 : x < 1 := by dsimp [x]; linarith
    have hxlo : 1/3 ≤ x := by dsimp [x]; linarith
    have hbb : 0 < x*((1-x)/2)^2 := by positivity
    have hb : 0 < 3*bead x := by unfold bead; positivity
    have hgb := binary_gibbs hr hr' hx hb
    have hsc := (qutrit_profile hs hpoly hxlo hx1.le).1
    have hsum : 0 < x+3*bead x := by positivity
    exact (pure_coherent_gibbs_form hr hr').le.trans
      (hgb.trans (Real.log_le_log hsum hsc))
  · subst m
    norm_num [pureCoherent, H]
    exact hls

theorem pure_coherent_attainment {s : ℝ} (hs : 1 < s) (hpoly : s^3 = s^2+1) :
    ∃ m : ℝ, 0 < m ∧ m < 1 ∧ m = (3*xCoord s-1)/2 ∧ pureCoherent m = Real.log s := by
  have hs0 : 0 < s := by linarith
  have hcube : 1 < s^3 := by nlinarith [sq_nonneg s, sq_pos_of_pos hs0]
  have hd : 0 < s^3+2 := by positivity
  let x := xCoord s
  have hxlow : 1/3 < x := by
    unfold x xCoord
    apply (lt_div_iff₀ hd).2
    linarith
  have hxhigh : x < 1 := (div_lt_one hd).2 (by linarith)
  let m := (3*x-1)/2
  have hm : 0 < m := by dsimp [m]; linarith
  have hm' : m < 1 := by dsimp [m]; linarith
  have hmrel : (1+2*m)/3 = x := by dsimp [m]; ring
  have hmweight : x = m*s := by
    dsimp [x, m, xCoord]
    field_simp [hd.ne']
    nlinarith [congrArg (fun z : ℝ => s*z) hpoly]
  have h1 : 0 < 1-m := by linarith
  have hsum : x+3*bead x = s := (qutrit_profile hs hpoly hxlow.le hxhigh.le).2.mpr rfl
  have hbw : 3*bead x = (1-m)*s := by linarith
  refine ⟨m, hm, hm', rfl, ?_⟩
  rw [pure_coherent_gibbs_form hm hm', hmrel, hbw, hmweight,
    Real.log_mul hm.ne' hs0.ne', Real.log_mul h1.ne' hs0.ne']
  unfold H
  ring

#print axioms pure_coherent_attainment

#print axioms binary_gibbs
#print axioms pure_coherent_gibbs_form
#print axioms pure_coherent_upper
end PlatypusV2.M4ScalarMaximum

module
public import DeGregorio.Expansion

/-!
# Variation on a short interval of labels

A bounded convex function decreases and then increases. Integrate its
derivative on either side of a minimizer, allowing the minimizer to be
an endpoint. The power 99 is exactly 50(1 + 49/50).
-/

@[expose] public section
open Set Real MeasureTheory
namespace DeGregorio.Flat

theorem convex_variation {a b M : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (hv : ConvexOn ℝ (Icc a b) f) (hd : ∀ x ∈ Icc a b, HasDerivAt f (g x) x)
    (hg : ContinuousOn g (Icc a b)) (hb : ∀ x ∈ Icc a b, 0 ≤ f x ∧ f x ≤ M) :
    (∫ x in a..b, |g x|) ≤ 2 * M := by
  obtain ⟨c, hc, he⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab)
    (continuous_of_derivatives hd)
  have hm := isMinOn_iff.mp he
  have h₁ := hg.mono (Icc_subset_Icc_right hc.2)
  have h₂ := hg.mono (Icc_subset_Icc_left hc.1)
  have hl : (∫ x in a..c, |g x|) = -(f c - f a) := by
    rw [intervalIntegral.integral_congr_Ioo_of_le hc.1 (g := fun x => -g x) (by
      intro x hx
      have hx' := Icc_subset_Icc_right hc.2 (Ioo_subset_Icc_self hx)
      have hs := hv.le_slope_of_hasDerivAt hx' hc hx.2 (hd x hx')
      rw [slope_def_field] at hs
      exact abs_of_nonpos (hs.trans (div_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr (hm x hx')) (sub_nonneg.mpr hx.2.le)))),
      intervalIntegral.integral_neg]
    congr 1
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt _
      (h₁.intervalIntegrable_of_Icc hc.1)
    rw [uIcc_of_le hc.1]
    exact fun x hx => hd x (Icc_subset_Icc_right hc.2 hx)
  have hr : (∫ x in c..b, |g x|) = f b - f c := by
    rw [intervalIntegral.integral_congr_Ioo_of_le hc.2 (g := g) (by
      intro x hx
      have hx' := Icc_subset_Icc_left hc.1 (Ioo_subset_Icc_self hx)
      have hs := hv.slope_le_of_hasDerivAt hc hx' hx.1 (hd x hx')
      rw [slope_def_field] at hs
      exact abs_of_nonneg ((div_nonneg (sub_nonneg.mpr (hm x hx'))
        (sub_nonneg.mpr hx.1.le)).trans hs))]
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt _
      (h₂.intervalIntegrable_of_Icc hc.2)
    rw [uIcc_of_le hc.2]
    exact fun x hx => hd x (Icc_subset_Icc_left hc.1 hx)
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (h₁.abs.intervalIntegrable_of_Icc (μ := volume) hc.1)
    (h₂.abs.intervalIntegrable_of_Icc hc.2), hl, hr]
  linarith only [(hb c hc).1, (hb a (left_mem_Icc.mpr hab)).2, (hb b (right_mem_Icc.mpr hab)).2]

private theorem variation_point {F : ℝ → ℝ} {a b C R x : ℝ} (hab : a ≤ b)
    (hl : b - a ≤ 1) (hc : 0 ≤ C) (hx : x ∈ Icc a b)
    (hd : DifferentiableAt ℝ F x) (hr : (b - a) * exp (F x / 50) ≤ R) :
    (b - a) ^ 99 * |deriv (fun z => exp (F z)) x| ≤
      2 * R ^ 99 * (|tiltSlope F C a x| + 2 * C) := by
  have hs : (b - a) ^ 99 * exp (F x) ≤ R ^ 99 * Y F x := by
    have hpow := pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr hab) (exp_pos _).le) hr 99
    rw [mul_pow, ← exp_natCast_mul] at hpow
    have ht := mul_le_mul_of_nonneg_right hpow (Y_pos F x).le
    rw [mul_assoc, Y, ← exp_add,
      show (↑(99 : ℕ) : ℝ) * (F x / 50) + -49 / 50 * F x = F x by norm_num; ring] at ht
    exact ht
  have hy : Y F x * |deriv F x| ≤ 2 * (|tiltSlope F C a x| + 2 * C) := by
    have hl' : 2 * C * (x - a) ≤ 2 * C :=
      mul_le_of_le_one_right (by positivity) (by linarith [hx.2])
    have hs' := abs_sub (tiltSlope F C a x) (2 * C * (x - a))
    rw [show tiltSlope F C a x - 2 * C * (x - a) = Y F x * (-49 / 50 * deriv F x) by
      unfold tiltSlope; ring, abs_mul, abs_of_pos (Y_pos F x), abs_mul,
      abs_of_neg (by norm_num : (-49 : ℝ) / 50 < 0),
      abs_of_nonneg (mul_nonneg (by positivity : 0 ≤ 2 * C) (sub_nonneg.mpr hx.1))] at hs'
    linarith only [hs', hl', hc, abs_nonneg (tiltSlope F C a x)]
  have hR := (mul_nonneg (sub_nonneg.mpr hab) (exp_pos _).le).trans hr
  rw [hd.hasDerivAt.exp.deriv, abs_mul, abs_of_pos (exp_pos _)]
  linarith only [mul_le_mul_of_nonneg_right hs (abs_nonneg (deriv F x)),
    mul_le_mul_of_nonneg_left hy (pow_nonneg hR 99)]

/-- The variation estimate (3.4), including an explicit constant. -/
theorem jacobian_variation {a b C L : ℝ} (hab : a < b) (hl : b - a ≤ 1) (hc : 0 ≤ C)
    (F : ℝ → ℝ) (h : ∀ x ∈ Icc a b, 0 ≤ F x)
    (hd : ∀ x ∈ Icc a b, DifferentiableAt ℝ F x)
    (hdd : ∀ x ∈ Icc a b, DifferentiableAt ℝ (deriv F) x)
    (hbound : ∀ x ∈ Icc a b, deriv (deriv F) x ≤ C + 93 / 100 * deriv F x ^ 2)
    (hm : (∫ x in a..b, exp (F x)) ≤ L) :
    (b - a) ^ 99 * (∫ x in a..b, |deriv (fun z => exp (F z)) x|) ≤
      4 * (1 + 2 * C) * (4 * (1 + C) * L) ^ 99 := by
  let R := 4 * (1 + C) * L
  have hv := tilt_convex F hc h hd hdd hbound
  have cf : ContinuousOn F (Icc a b) := fun x hx => (hd x hx).continuousAt.continuousWithinAt
  have ce := Real.continuous_exp.comp_continuousOn cf
  have cr x hx := contract_length (x := x) hab hc hl hx h hv (ce.intervalIntegrable_of_Icc hab.le) hm
  have hR : 0 ≤ R := (mul_nonneg (sub_nonneg.mpr hab.le)
    (exp_pos _).le).trans (cr a (left_mem_Icc.mpr hab.le))
  have cs := continuous_of_derivatives (fun x hx => slope_deriv (hd x hx) (hdd x hx) C a)
  have hvar := convex_variation hab.le hv (fun x hx => tilted_deriv (hd x hx) C a) cs
    (fun x hx => tilt_bounds F hc hl hx (h x hx))
  have cd : ContinuousOn (deriv (fun z => exp (F z))) (Icc a b) := by
    have cd' : ContinuousOn (deriv F) (Icc a b) :=
      fun x hx => (hdd x hx).continuousAt.continuousWithinAt
    exact (ce.mul cd').congr (fun x hx => (hd x hx).hasDerivAt.exp.deriv)
  have it := cs.abs.intervalIntegrable_of_Icc (μ := volume) hab.le
  have hcomp := intervalIntegral.integral_mono_on hab.le
    ((cd.abs.intervalIntegrable_of_Icc (μ := volume) hab.le).const_mul ((b - a) ^ 99))
    ((it.add (intervalIntegrable_const (c := 2 * C))).const_mul (2 * R ^ 99))
    (fun x hx => variation_point hab.le hl hc hx (hd x hx) (cr x hx))
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add it intervalIntegrable_const, intervalIntegral.integral_const,
    smul_eq_mul] at hcomp
  refine hcomp.trans ?_
  change 2 * R ^ 99 * _ ≤ 4 * (1 + 2 * C) * R ^ 99
  have hh : (∫ x in a..b, |tiltSlope F C a x|) + (b - a) * (2 * C) ≤ 2 * (1 + 2 * C) := by
    linarith only [hvar, mul_le_mul_of_nonneg_right hl hc]
  linarith only [mul_le_mul_of_nonneg_left hh (pow_nonneg hR 99)]

end DeGregorio.Flat

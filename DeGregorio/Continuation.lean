module
public import DeGregorio.Osgood

/-!
# Absorption and the full scalar closure of (11.1)

The time horizon is open on the right. The constant K is independent of
both this horizon and the function R. The argument works for every positive
power saving, including the 1/2000 of the paper.
-/

@[expose] public section
open Set Real MeasureTheory Filter
namespace DeGregorio.Continuation

theorem absorb_at_infinity {δ p C : ℝ} (hδ : 0 < δ) (hp : 0 ≤ p) (hC : 0 ≤ C) :
    ∀ᶠ x : ℝ in atTop, C * (x ^ (1 - δ) * (1 + log x) ^ p) ≤ x / 2 := by
  have est := ((isLittleO_log_rpow_rpow_atTop p hδ).const_mul_left
    (C * 2 ^ p)).def (by norm_num : 0 < (1 : ℝ) / 2)
  filter_upwards [est, eventually_ge_atTop (exp 1)] with x hx hx'
  have hx₀ := (exp_pos _).trans_le hx'
  have hl : 1 ≤ log x := by simpa only [log_exp] using log_le_log (exp_pos 1) hx'
  have hl₀ : 0 ≤ log x := by linarith
  have hs : C * 2 ^ p * log x ^ p ≤ 1 / 2 * x ^ δ := by
    simpa only [Real.norm_of_nonneg (show 0 ≤ C * 2 ^ p * log x ^ p by positivity),
      Real.norm_of_nonneg (Real.rpow_nonneg hx₀.le δ)] using hx
  calc
    _ ≤ C * (x ^ (1 - δ) * (2 * log x) ^ p) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by linarith : 0 ≤ 1 + log x) (by linarith) hp)
        (by positivity)) hC
    _ = x ^ (1 - δ) * (C * 2 ^ p * log x ^ p) := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hl₀]
      ring
    _ ≤ x ^ (1 - δ) * (1 / 2 * x ^ δ) := mul_le_mul_of_nonneg_left hs (by positivity)
    _ = x / 2 := by
      rw [← mul_assoc, mul_comm (x ^ (1 - δ)), mul_assoc, ← Real.rpow_add hx₀,
        sub_add_cancel, Real.rpow_one]
      ring

theorem absorption {δ p C : ℝ} (hδ : 0 < δ) (hp : 0 ≤ p) (hC : 0 ≤ C) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ x y : ℝ, 0 ≤ y →
      x ≤ C * (1 + x ^ (1 - δ) * (1 + log x) ^ p + y) → x ≤ K * (1 + y) := by
  obtain ⟨M, hM⟩ := eventually_atTop.1 (absorb_at_infinity hδ hp hC)
  let K := max 1 (max M (2 * C))
  have hK : 1 ≤ K := le_max_left _ _
  have hm : M ≤ K := (le_max_left _ (2 * C)).trans (le_max_right _ _)
  have hc : 2 * C ≤ K := (le_max_right M _).trans (le_max_right _ _)
  refine ⟨K, hK, fun x y hy h => ?_⟩
  by_cases hl : M ≤ x
  · have h₁ := hM x hl
    have h₂ := mul_le_mul_of_nonneg_right hc (by linarith : 0 ≤ 1 + y)
    linarith only [h, h₁, h₂]
  · have hyK := mul_nonneg (by linarith : 0 ≤ K) hy
    linarith only [not_le.mp hl, hm, hyK]

/-- Bound on every compact subinterval and at every time before T.
The real exponent p may be arbitrarily large. -/
theorem running_bound {δ p C : ℝ} (hδ : 0 < δ) (hp : 0 ≤ p) (hC : 0 ≤ C) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (T : ℝ) (R : ℝ → ℝ), ContinuousOn R (Ico 0 T) →
      (∀ t ∈ Ico 0 T, 1 ≤ R t) →
      (∀ t ∈ Ico 0 T, R t ≤ C * (1 + R t ^ (1 - δ) * (1 + log (R t)) ^ p +
        ∫ s in (0 : ℝ)..t, R s * (1 + log (R s)))) →
      ∀ t ∈ Ico 0 T, R t ≤ exp ((1 + log K) * exp (K * t) - 1) := by
  obtain ⟨K, hK, ha⟩ := absorption hδ hp hC
  refine ⟨K, hK, fun T R hc hl h t ht => ?_⟩
  have hi : Icc 0 t ⊆ Ico 0 T := fun _ hx => ⟨hx.1, hx.2.trans_lt ht.2⟩
  refine osgood ht.1 hK R (hc.mono hi) (fun s hs => hl s (hi hs)) ?_
  intro s hs
  apply ha _ _ _ (h s (hi hs))
  refine intervalIntegral.integral_nonneg hs.1 (fun v hv => ?_)
  have hv₁ := hl v (hi ⟨hv.1, hv.2.trans hs.2⟩)
  exact mul_nonneg (by linarith) (by linarith [log_nonneg hv₁])

/-- The power saving in the last display (11.1) of the manuscript. -/
theorem continuation_estimate {p C : ℝ} (hp : 0 ≤ p) (hC : 0 ≤ C) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (T : ℝ) (R : ℝ → ℝ), ContinuousOn R (Ico 0 T) →
      (∀ t ∈ Ico 0 T, 1 ≤ R t) →
      (∀ t ∈ Ico 0 T, R t ≤ C * (1 + R t ^ ((1999 : ℝ) / 2000) * (1 + log (R t)) ^ p +
        ∫ s in (0 : ℝ)..t, R s * (1 + log (R s)))) →
      ∀ t ∈ Ico 0 T, R t ≤ exp ((1 + log K) * exp (K * T) - 1) := by
  obtain ⟨K, hK, hk⟩ := running_bound (by norm_num : (0 : ℝ) < 1/2000) hp hC
  rw [show (1 : ℝ) - 1 / 2000 = 1999 / 2000 by norm_num] at hk
  refine ⟨K, hK, fun T R hc hl h t ht => (hk T R hc hl h t ht).trans ?_⟩
  apply exp_le_exp.mpr
  exact sub_le_sub
    (mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2.le (by linarith)))
      (by linarith [log_nonneg hK])) le_rfl

end DeGregorio.Continuation

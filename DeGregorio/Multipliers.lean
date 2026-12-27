module
public import DeGregorio.Interval
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The two multiplier comparisons, Sections 7 and 10

These are pointwise estimates on the exact symbols, without assumptions
on frequencies. Identification of the integral operators with these
multipliers is a separate analytic step.
-/

@[expose] public section
open Set Real
namespace DeGregorio.Symbol

theorem cosh_quadratic {x : ℝ} (hx : 0 ≤ x) : 1 + x ^ 2 / 2 ≤ cosh x := by
  have hy : 0 ≤ x / 2 := by linarith
  have hs : (x / 2) ^ 2 ≤ sinh (x / 2) ^ 2 := pow_le_pow_left₀ hy (self_le_sinh_iff.mpr hy) 2
  have h := cosh_two_mul (x / 2)
  rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0), cosh_sq] at h
  linarith only [h, hs]

theorem sinh_cubic {x : ℝ} (hx : 0 ≤ x) : x + x ^ 3 / 6 ≤ sinh x := by
  have h := integral_le_boundary hx (g := fun t => sinh t - (t + t ^ 3 / 6))
    (f := fun _ => 0) continuousOn_const (fun t ht => by
      have hd := hasDerivAt_id' t
      refine ⟨_, (hasDerivAt_sinh t).fun_sub (hd.fun_add ((hd.fun_pow 3).div_const 6)), ?_⟩
      norm_num
      linarith only [cosh_quadratic ht.1])
  simp only [intervalIntegral.integral_zero, sinh_zero] at h
  linarith

private theorem signed_sinh (z : ℝ) :
    π * z ^ 2 + π ^ 3 * z ^ 4 / 6 ≤ z * sinh (π * z) := by
  rcases le_total 0 z with hz | hz
  · linarith only [mul_le_mul_of_nonneg_left (sinh_cubic (mul_nonneg pi_pos.le hz)) hz]
  · have hn := neg_nonneg.mpr hz
    have h := mul_le_mul_of_nonneg_left (sinh_cubic (mul_nonneg pi_pos.le hn)) hn
    rw [mul_neg, sinh_neg] at h
    linarith only [h]

/-- Dissipation symbol in the logarithmic ray coordinate. -/
noncomputable def mu (z : ℝ) := 2 * π * z * tanh (π * z)

theorem diagonal_general {C : ℝ} (hC : 0 ≤ C) (hc : 24 ≤ C * π ^ 2) (z : ℝ) :
    π * z ^ 2 * (C + 4 * z ^ 2) / cosh (π * z) ≤ C / (2 * π) * mu z := by
  have h₁ := mul_le_mul_of_nonneg_left (signed_sinh z) hC
  have h₂ := mul_le_mul_of_nonneg_right hc (mul_nonneg pi_pos.le (by positivity : 0 ≤ z ^ 4))
  have h : π * z ^ 2 * (C + 4 * z ^ 2) ≤ C * z * sinh (π * z) := by
    linarith only [h₁, h₂]
  calc
    _ ≤ (C * z * sinh (π * z)) / cosh (π * z) :=
        div_le_div_of_nonneg_right h (cosh_pos _).le
    _ = _ := by
      unfold mu
      rw [tanh_eq_sinh_div_cosh]
      have hp := pi_pos
      have hh := cosh_pos (π * z)
      field_simp

/-- Only c = 3/4 makes the signed numerator vanish at frequency zero. -/
theorem cancellation (c : ℝ) :
    ((0 : ℝ) ^ 2 + 9 / 4) * (1 + 4 * (0 : ℝ) ^ 2) - c * (3 + 4 * (0 : ℝ) ^ 2) = 0 ↔
      c = 3 / 4 := by
  constructor <;> intro h <;> linarith

theorem signed_multiplier (z : ℝ) :
    π * ((z ^ 2 + 9 / 4) * (1 + 4 * z ^ 2) - 3 / 4 * (3 + 4 * z ^ 2)) / cosh (π * z) ≤
      2 * (7 / (4 * π)) * mu z := by
  have hx : (3 : ℝ) ^ 2 ≤ π ^ 2 := pow_le_pow_left₀ (by norm_num) pi_gt_three.le 2
  convert diagonal_general (by norm_num : (0 : ℝ) ≤ 7) (by linarith) z using 1 <;> ring

theorem signed_gap : 0 < (1 / π) * (3 / 4 - 7 / (4 * π)) := by
  have hp := pi_pos
  have hk : 7 / (4 * π) < 3 / 4 := by
    rw [div_lt_iff₀ (by positivity)]
    linarith [pi_gt_three]
  exact mul_pos (by positivity) (sub_pos.mpr hk)

/-- After halving, each profile pays exactly the coefficient used in Section 11. -/
theorem diagonal (z : ℝ) :
    (π * z ^ 2 * (10 - 4 * (99 / 100) + 4 * z ^ 2) / cosh (π * z)) / 2 ≤
      151 / (100 * π) * mu z := by
  have hx : (3 : ℝ) ^ 2 ≤ π ^ 2 := pow_le_pow_left₀ (by norm_num) pi_gt_three.le 2
  have h := diagonal_general (by norm_num : (0 : ℝ) ≤ 10 - 4 * (99 / 100)) (by linarith) z
  calc
    _ ≤ ((10 - 4 * (99 / 100)) / (2 * π) * mu z) / 2 :=
      div_le_div_of_nonneg_right h (by norm_num)
    _ = _ := by ring

theorem diagonal_gap : 151 / (100 * π) < 481 / 1000 ∧ (481 : ℝ) / 1000 < 99 / 100 := by
  constructor
  · rw [div_lt_iff₀ (by positivity)]
    linarith [pi_gt_d2]
  · norm_num

end DeGregorio.Symbol

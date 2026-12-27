module
public import DeGregorio.LogKernel
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Laplace representation of the circle comparison kernels

This step works at every positive real exponent, in particular at 1 and 3.
The positivity of the integral also certifies ordinary integrability.
-/

@[expose] public section
open MeasureTheory Real Set
namespace DeGregorio.Mixed

/-- The factor from one of the two rays at a positive frequency. -/
noncomputable def pulse (k ξ r : ℝ) := (ξ * r) ^ (k / 2) * exp (-(ξ * r))

/-- The product integrand, including the Gamma normalization. -/
noncomputable def frequency (k r s h ξ : ℝ) :=
  exp (-ξ * h) * pulse k ξ r * pulse k ξ s / (Gamma k * ξ)

theorem W_pos {r s h : ℝ} (hr : 0 < r) (hs : 0 < s) (hh : 0 ≤ h) : 0 < W r s h := by
  unfold W
  positivity

theorem W_le_half {r s h : ℝ} (hr : 0 < r) (hs : 0 < s) (hh : 0 ≤ h) : W r s h ≤ 1 / 2 := by
  have hu := sqrt_nonneg (r * s)
  have h := sq_sqrt (mul_pos hr hs).le
  have h₂ : √(r * s) ≤ (r + s) / 2 := by
    have hm := sq_nonneg (r - s)
    nlinarith only [hr, hs, hu, h, hm]
  unfold W
  rw [div_le_iff₀ (by positivity)]
  linarith

theorem frequency_nonneg {r s ξ k : ℝ} (hk : 0 < k) (hr : 0 < r) (hs : 0 < s)
    (hξ : 0 < ξ) (h : ℝ) : 0 ≤ frequency k r s h ξ := by
  unfold frequency pulse
  positivity

private theorem factor {r s ξ : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hξ : 0 < ξ) (h k : ℝ) :
    frequency k r s h ξ =
      ((√(r * s)) ^ k / Gamma k) * (ξ ^ (k - 1) * exp (-((r + s + h) * ξ))) := by
  have h₁ : (√(r * s)) ^ k = r ^ (k / 2) * s ^ (k / 2) := by
    rw [sqrt_eq_rpow, ← rpow_mul (mul_pos hr hs).le, show (1 : ℝ) / 2 * k = k / 2 by ring,
      mul_rpow hr.le hs.le]
  have h₂ : ξ ^ k = ξ ^ (k / 2) * ξ ^ (k / 2) := by
    rw [← rpow_add hξ, add_halves]
  have h₃ : exp (-((r + s + h) * ξ)) = exp (-ξ * h) * exp (-(ξ * r)) * exp (-(ξ * s)) := by
    rw [← exp_add, ← exp_add]
    congr 1
    ring
  unfold frequency pulse
  rw [h₁, rpow_sub_one hξ.ne', h₂, h₃, mul_rpow hξ.le hr.le, mul_rpow hξ.le hs.le]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem laplace {r s h k : ℝ} (hk : 0 < k) (hr : 0 < r) (hs : 0 < s) (hh : 0 ≤ h) :
    (∫ ξ in Ioi (0 : ℝ), frequency k r s h ξ) = W r s h ^ k := by
  have hd : 0 < r + s + h := by positivity
  have hg := Gamma_pos_of_pos hk
  calc
    _ = ∫ ξ in Ioi (0 : ℝ), ((√(r * s)) ^ k / Gamma k) *
          (ξ ^ (k - 1) * exp (-((r + s + h) * ξ))) :=
      setIntegral_congr_fun measurableSet_Ioi (fun _ hξ => factor hr hs hξ h k)
    _ = _ := by
      rw [integral_const_mul, integral_rpow_mul_exp_neg_mul_Ioi hk hd]
      unfold W
      rw [div_rpow (sqrt_nonneg _) hd.le, div_rpow zero_le_one hd.le, one_rpow]
      field_simp

theorem frequency_integrable {r s h k : ℝ} (hk : 0 < k) (hr : 0 < r)
    (hs : 0 < s) (hh : 0 ≤ h) : IntegrableOn (frequency k r s h) (Ioi (0 : ℝ)) := by
  by_contra hn
  have hp := rpow_pos_of_pos (W_pos hr hs hh) k
  rw [← laplace hk hr hs hh, integral_undef hn] at hp
  exact lt_irrefl _ hp

end DeGregorio.Mixed

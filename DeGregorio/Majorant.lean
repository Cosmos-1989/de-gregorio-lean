module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# The sign of the difference of the two kernels in Section 10

The normalized coordinates x = r/d and y = s/d satisfy x+y ≤ 1.
All signs are decided by identities over the reals, including x+y=1.
-/

@[expose] public section
namespace DeGregorio.Mixed

def remainder (u v : ℝ) : ℝ :=
  200 * u ^ 2 * v + u * (178 * v ^ 2 - 41 * v + 4) + v * (11 * v ^ 2 - 8 * v + 4)

theorem remainder_pos {u v : ℝ} (hu : 0 < u) (hv : 0 ≤ v) : 0 < remainder u v := by
  have h₁ : 0 < 178 * v ^ 2 - 41 * v + 4 := by
    linarith only [sq_nonneg (356 * v - 41)]
  have h₂ : 0 < 11 * v ^ 2 - 8 * v + 4 := by
    linarith only [sq_nonneg (22 * v - 8)]
  unfold remainder
  exact add_pos_of_pos_of_nonneg
    (add_pos_of_nonneg_of_pos (by positivity) (mul_pos hu h₁)) (mul_nonneg hv h₂.le)

/-- The normalized mixed density kernel, divided by √(xy). -/
noncomputable def densitySymbol (x y : ℝ) : ℝ :=
  96 * (x * y) ^ 2 - 2 * (99 / 100) *
    (y ^ 2 * (1 + 2 * x) / (1 - x) + x ^ 2 * (1 + 2 * y) / (1 - y))

/-- Normalized mixed logarithmic derivative of 8W³ + (9 − 4c)W. -/
noncomputable def comparisonSymbol (x y : ℝ) : ℝ :=
  (72 * (x * y) + (9 - 4 * (99 / 100))) * (1 / 2 - x) * (1 / 2 - y) +
    (24 * (x * y) + (9 - 4 * (99 / 100))) * (x * y)

theorem difference_certificate {x y : ℝ} (hx : x < 1) (hy : y < 1) :
    (1 - x) * (1 - y) * (comparisonSymbol x y - densitySymbol x y) =
      9 / 50 * remainder (x * y) (1 - x - y) := by
  have hx' := sub_pos.mpr hx
  have hy' := sub_pos.mpr hy
  unfold comparisonSymbol densitySymbol remainder
  field_simp
  ring

theorem normalized_majorant {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (h : x + y ≤ 1) :
    densitySymbol x y < comparisonSymbol x y := by
  have hx' : x < 1 := by linarith
  have hy' : y < 1 := by linarith
  have hc := difference_certificate hx' hy'
  have hp := remainder_pos (mul_pos hx hy) (by linarith : 0 ≤ 1 - x - y)
  have hh : 0 < (1 - x) * (1 - y) * (comparisonSymbol x y - densitySymbol x y) := by
    rw [hc]
    positivity
  exact sub_pos.mp (pos_of_mul_pos_right hh
    (mul_nonneg (sub_nonneg.mpr hx'.le) (sub_nonneg.mpr hy'.le)))

end DeGregorio.Mixed

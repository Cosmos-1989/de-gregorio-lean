module
public import DeGregorio.Interval

/-!
# The radial estimate in Section 3

A rational multiplier replaces the integration of log (Z/r) at zero.
The remainder after completing the square is nonnegative all the way to Z.
-/

@[expose] public section
open Set MeasureTheory

namespace DeGregorio.Flat

private def den (Z r : ℝ) := 4 * Z ^ 4 - 2 * Z ^ 2 * r ^ 2 - r ^ 4
private noncomputable def M (Z r : ℝ) := 8 * Z ^ 4 * r ^ 2 / den Z r
private noncomputable def M' (Z r : ℝ) := 16 * r * Z ^ 4 * (4 * Z ^ 4 + r ^ 4) / den Z r ^ 2

private theorem powers {Z r : ℝ} (hr : r ∈ Icc 0 Z) :
    r ^ 4 ≤ Z ^ 4 ∧ r ^ 2 * Z ^ 2 ≤ Z ^ 4 := by
  refine ⟨pow_le_pow_left₀ hr.1 hr.2 4, ?_⟩
  calc
    _ ≤ Z ^ 2 * Z ^ 2 := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hr.1 hr.2 2) (sq_nonneg Z)
    _ = _ := by ring

private theorem den_pos {Z r : ℝ} (hZ : 0 < Z) (hr : r ∈ Icc 0 Z) : 0 < den Z r := by
  obtain ⟨h₁, h₂⟩ := powers hr
  unfold den
  linarith only [h₁, h₂, pow_pos hZ 4]

private theorem M_deriv {Z r : ℝ} (hZ : 0 < Z) (hr : r ∈ Icc 0 Z) :
    HasDerivAt (M Z) (M' Z r) r := by
  have hd := (hasDerivAt_id' r)
  have h := (((hd.fun_pow 2).const_mul (8 * Z ^ 4)).fun_div
    (((hasDerivAt_const r (4 * Z ^ 4)).sub ((hd.fun_pow 2).const_mul (2 * Z ^ 2))).sub
      (hd.fun_pow 4)) (den_pos hZ hr).ne')
  convert h using 1 <;> try rfl
  simp only [M', den, Pi.sub_apply]
  norm_num
  ring

private theorem M_bound {Z r : ℝ} (hZ : 0 < Z) (hr : r ∈ Icc 0 Z) (u v : ℝ) :
    4 * (r * u ^ 2) - Z ^ 2 * (r * v ^ 2) ≤ M' Z r * u ^ 2 + M Z r * (2 * u * v) := by
  obtain ⟨h₁, h₂⟩ := powers hr
  have hd := den_pos hZ hr
  have hr0 := hr.1
  have hc : 0 ≤ 8 * Z ^ 4 - 4 * r ^ 2 * Z ^ 2 - r ^ 4 := by
    linarith only [h₁, h₂, pow_pos hZ 4]
  rw [← sub_nonneg]
  have hid :
      (M' Z r * u ^ 2 + M Z r * (2 * u * v) - (4 * (r * u ^ 2) - Z ^ 2 * (r * v ^ 2))) =
      (r * Z ^ 2 * (den Z r * v + 8 * r * Z ^ 2 * u) ^ 2 +
      4 * r ^ 5 * (8 * Z ^ 4 - 4 * r ^ 2 * Z ^ 2 - r ^ 4) * u ^ 2) / den Z r ^ 2 := by
    unfold M' M
    field_simp
    unfold den
    ring
  rw [hid]
  positivity

/-- The exact constant used to treat the term involving the initial vorticity.
The weight vanishes at zero, and only the value at the far endpoint is prescribed. -/
theorem radial_poincare {Z : ℝ} (hZ : 0 < Z) (A a : ℝ → ℝ)
    (hA : ∀ r ∈ Icc 0 Z, HasDerivAt A (a r) r)
    (ha : ContinuousOn a (Icc 0 Z)) (hAZ : A Z = 0) :
    (∫ r in (0 : ℝ)..Z, r * A r ^ 2) ≤
      Z ^ 2 / 4 * (∫ r in (0 : ℝ)..Z, r * a r ^ 2) := by
  have hu : ContinuousOn (fun r => r * A r ^ 2) (Icc 0 Z) :=
    continuousOn_id.mul ((continuous_of_derivatives hA).pow 2)
  have hv : ContinuousOn (fun r => r * a r ^ 2) (Icc 0 Z) :=
    continuousOn_id.mul (ha.pow 2)
  have h := integral_le_boundary hZ.le
    (g := fun r => M Z r * A r ^ 2)
    (f := fun r => 4 * (r * A r ^ 2) - Z ^ 2 * (r * a r ^ 2))
    ((continuousOn_const.mul hu).sub (continuousOn_const.mul hv))
    (fun r hr => by
      refine ⟨_, (M_deriv hZ hr).fun_mul ((hA r hr).fun_pow 2), ?_⟩
      simpa using M_bound hZ hr (A r) (a r))
  rw [intervalIntegral.integral_sub
      ((hu.intervalIntegrable_of_Icc hZ.le).const_mul 4)
      ((hv.intervalIntegrable_of_Icc hZ.le).const_mul (Z ^ 2)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hAZ] at h
  have hz : M Z 0 = 0 := by simp [M]
  rw [hz] at h
  linarith

end DeGregorio.Flat

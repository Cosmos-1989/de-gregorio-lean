module
public import DeGregorio.ProfileDrop

/-!
# Time integration of the vorticity correction

The identity J Fα = Jα lets us estimate the correction by the total
variation of J at each time. Fubini is applied only to continuous
functions on compact rectangles.
-/

@[expose] public section
noncomputable section
open Set Real MeasureTheory
namespace DeGregorio.Flat
open Flow

theorem scale_costs {C : ℝ} (hc : 0 ≤ C) :
    0 ≤ stretchCost C ∧ 0 ≤ variationCost C := by
  unfold stretchCost variationCost
  constructor <;> positivity

def oscCost (C : ℝ) := 2 * π + variationCost C

theorem osc_nonneg {C : ℝ} (hc : 0 ≤ C) : 0 ≤ oscCost C :=
  add_nonneg two_pi_pos.le (scale_costs hc).2

namespace Window
variable {w u X : Field} {a b T C H : ℝ} (h : Window w u X a b T)
include h

theorem flux_eq (x : ℝ) :
    flux w X T x = w 0 x * dx w 0 x * dx X T x + w 0 x ^ 2 * dx (dx X) T x := by
  rw [flux, h.advect, h.transported_slope, grad]
  have hj := (h.jac_pos x).ne'
  field_simp

theorem flux_bound {x : ℝ} (hw : |w 0 x * dx w 0 x| ≤ H) (hv : w 0 x ^ 2 ≤ H) :
    |flux w X T x| ≤ H * dx X T x + H * |dx (dx X) T x| := by
  rw [h.flux_eq]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_of_pos (h.jac_pos x)]
    exact mul_le_mul_of_nonneg_right hw (h.jac_pos x).le
  · rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_right hv (abs_nonneg _)

theorem flux_integral (hi : Initial w u a b C) (hn : 0 ≤ H)
    (hw : ∀ x ∈ Icc a b, |w 0 x * dx w 0 x| ≤ H ∧ w 0 x ^ 2 ≤ H) :
    (b - a) ^ 99 * (∫ x in a..b, |flux w X T x|) ≤ H * oscCost C := by
  have cj := (h.final.smooth.space_smooth.space T).continuous
  have ck := (h.final.smooth.space_smooth.space_smooth.space T).continuous.abs
  have ij := (cj.intervalIntegrable (μ := volume) a b).const_mul H
  have ik := (ck.intervalIntegrable (μ := volume) a b).const_mul H
  have hm := intervalIntegral.integral_mono_on h.pos.le
    ((h.flux_smooth.space T).continuous.abs.intervalIntegrable a b) (ij.add ik)
    (fun x hx => h.flux_bound (hw x hx).1 (hw x hx).2)
  rw [intervalIntegral.integral_add ij ik, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at hm
  have hl := sub_nonneg.mpr h.pos.le
  have hj := mul_le_mul (show (b-a)^99 ≤ 1 from pow_le_one₀ hl h.size)
    (h.image_bound (show b - a ≤ 2 * π by linarith [h.size, pi_gt_three]))
    (intervalIntegral.integral_nonneg h.pos.le (fun x _ => (h.jac_pos x).le)) zero_le_one
  rw [one_mul] at hj
  refine (mul_le_mul_of_nonneg_left hm (pow_nonneg hl 99)).trans ?_
  have he := mul_le_mul_of_nonneg_left (add_le_add hj (h.variation hi)) hn
  unfold oscCost
  rw [mul_add, mul_left_comm _ H, mul_left_comm _ H (∫ x in a..b, |dx (dx X) T x|), ← mul_add]
  exact he

theorem theta_integral (hi : Initial w u a b C) (hn : 0 ≤ H)
    (hw : ∀ x ∈ Icc a b, |w 0 x * dx w 0 x| ≤ H ∧ w 0 x ^ 2 ≤ H) :
    (b - a) ^ 99 * (∫ x in a..b, |theta w X T x|) ≤ H * oscCost C := by
  have cf := h.flux_smooth
  have hc := (ContDiff.continuous cf).abs
  have hm := intervalIntegral.integral_mono_on (μ := volume) h.pos.le
    ((cf.primitive_continuous h.time).abs.intervalIntegrable a b)
    ((cf.primitive_abs_continuous T).intervalIntegrable a b)
    (fun _ _ => intervalIntegral.abs_integral_le_integral_abs h.time)
  have he := rectangle_swap (a := 0) (b := T) (c := a) (d := b)
    (f := fun t x => |flux w X t x|) hc
  unfold primitive at hm
  rw [← he] at hm
  have hi' := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) (f := fun t x => |flux w X t x|) hc a b
  refine (mul_le_mul_of_nonneg_left hm (pow_nonneg (sub_nonneg.mpr h.pos.le) 99)).trans ?_
  rw [← intervalIntegral.integral_const_mul]
  refine (intervalIntegral.integral_mono_on h.time
    ((hi'.intervalIntegrable 0 T).const_mul ((b-a)^99))
    (g := fun _ => H * oscCost C) intervalIntegrable_const
    (fun _ ht => (h.restrict ht).flux_integral hi hn hw)).trans ?_
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  exact mul_le_of_le_one_left (mul_nonneg hn (osc_nonneg hi.nonneg)) (by linarith [h.brief])

end Window
end DeGregorio.Flat

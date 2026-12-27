module
public import DeGregorio.PeriodicBand

/-!
# The uniform half-Hölder estimate

For two centers at distance $d$, set $a=\sqrt d$. Use cancellation
at the center below $a$, Lipschitz dependence on the center between
$a$ and $1/a$, and the periodic primitive above $1/a$.
-/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Line

def oscillationCost (P : ℝ) := 8*P + 2*tailCost P

namespace Regular
variable {f : ℝ → ℝ} {P : ℝ} (h : Regular f P)
include h

theorem delta_modulus (x y : ℝ) {t : ℝ} (ht : 0 < t) :
    |delta f x t - delta f y t| ≤ 2 * P * |x-y| / t := by
  have hl := h.lip (x-t) (y-t)
  have hr := h.lip (x+t) (y+t)
  rw [sub_sub_sub_cancel_right] at hl
  rw [add_sub_add_right_eq_sub] at hr
  rw [delta,delta,← sub_div,abs_div,abs_of_pos ht]
  refine div_le_div_of_nonneg_right ?_ ht.le
  rw [show f (x-t)-f (x+t)-(f (y-t)-f (y+t)) =
      f (x-t)-f (y-t)-(f (x+t)-f (y+t)) by ring]
  exact (abs_sub _ _).trans ((add_le_add hl hr).trans_eq (by ring))

theorem band_modulus (x y : ℝ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    |band f b x - band f b y| ≤
      |band f a x - band f a y| + 2*P*|x-y|/a * b := by
  have hb : 0 ≤ 2*P*|x-y|/a :=
    div_nonneg (mul_nonneg (mul_nonneg two_pos.le h.nonneg) (abs_nonneg _)) ha.le
  have he : |∫ t in a..b, delta f x t - delta f y t| ≤ 2*P*|x-y|/a * b := by
    rw [← norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (C := 2*P*|x-y|/a) (fun t ht => ?_)).trans ?_
    · rw [uIoc_of_le hab] at ht
      rw [norm_eq_abs]
      exact (h.delta_modulus x y (ha.trans ht.1)).trans
        (div_le_div_of_nonneg_left
          (mul_nonneg (mul_nonneg two_pos.le h.nonneg) (abs_nonneg _)) ha ht.1.le)
    rw [abs_of_nonneg (sub_nonneg.mpr hab)]
    exact mul_le_mul_of_nonneg_left (sub_le_self _ ha.le) hb
  rw [intervalIntegral.integral_sub (h.delta_int x a b) (h.delta_int y a b)] at he
  rw [band,band,← intervalIntegral.integral_add_adjacent_intervals
    (h.delta_int x 0 a) (h.delta_int x a b),← intervalIntegral.integral_add_adjacent_intervals
    (h.delta_int y 0 a) (h.delta_int y a b),add_sub_add_comm]
  exact (abs_add_le _ _).trans (add_le_add le_rfl he)

theorem middle_bound (x y : ℝ) {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1)
    (he : |x-y| = a^2) : |band f a⁻¹ x - band f a⁻¹ y| ≤ 8*P*a := by
  have hl := h.band_modulus x y ha ha'
  have hu := h.band_modulus x y zero_lt_one ((one_le_inv₀ ha).mpr ha')
  have h₀ := (abs_sub (band f a x) (band f a y)).trans
    (add_le_add (h.band_bound x ha.le) (h.band_bound y ha.le))
  rw [he,show 2*P*a^2/a*1 = 2*P*a by field_simp] at hl
  rw [he,show 2*P*a^2/1*a⁻¹ = 2*P*a by field_simp] at hu
  linarith only [hl,hu,h₀]

end Regular
end DeGregorio.Line

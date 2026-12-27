module
public import DeGregorio.ThetaIntegral

/-! # Integrating the correction in the physical coordinate -/

@[expose] public section
noncomputable section
open Set Real MeasureTheory Filter
namespace DeGregorio.Flat
open Flow

structure FlatBounds (w : Field) (a b M : ℝ) : Prop where
  nonneg : 0 ≤ M
  value : ∀ x ∈ Icc a b, |w 0 x| ≤ M * (b-a)^300
  slope : ∀ x ∈ Icc a b, |dx w 0 x| ≤ M * (b-a)^300
  second : ∀ x ∈ Icc a b, |dx (dx w) 0 x| ≤ M * (b-a)^300

def squareScale (M l : ℝ) := M ^ 2 * l ^ 600
def thetaCost (C M : ℝ) := stretchCost C * M ^ 2 * oscCost C

theorem scale_product {x y M l : ℝ} (hx : |x| ≤ M * l ^ 300) (hy : |y| ≤ M * l ^ 300) :
    |x * y| ≤ squareScale M l := by
  rw [abs_mul, squareScale, show 600 = 300 * 2 by decide, pow_mul, ← mul_pow, sq]
  exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

theorem scale_square {x M l : ℝ} (hx : |x| ≤ M * l ^ 300) : x ^ 2 ≤ squareScale M l := by
  simpa only [← sq, abs_of_nonneg (sq_nonneg x)] using scale_product hx hx

theorem FlatBounds.forcing {w : Field} {a b M : ℝ} (hb : FlatBounds w a b M)
    (x : ℝ) (hx : x ∈ Icc a b) : forcing w x ≤ 3 / 2 * squareScale M (b-a) := by
  unfold Flow.forcing
  linarith only [scale_square (hb.slope x hx),
    (abs_le.mp (scale_product (hb.value x hx) (hb.second x hx))).1]

namespace Window
variable {w u X : Field} {a b T C M : ℝ} (h : Window w u X a b T)
include h

theorem weighted_theta (hi : Initial w u a b C) (hb : FlatBounds w a b M) :
    (∫ x in a..b, dx X T x * |theta w X T x|) ≤ thetaCost C M * (b-a)^451 := by
  have ht : Continuous (theta w X T) := h.flux_smooth.primitive_continuous h.time
  have cj := (h.final.smooth.space_smooth.space T).continuous
  have hl := sub_pos.mpr h.pos
  have h₁ := intervalIntegral.integral_mono_on (μ := volume) h.pos.le
    (((cj.mul ht.abs).intervalIntegrable a b).const_mul ((b-a)^50))
    ((ht.abs.intervalIntegrable a b).const_mul (stretchCost C))
    (fun x hx => by
      rw [Pi.mul_apply, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (h.expansion hi x hx) (abs_nonneg _))
  simp only [intervalIntegral.integral_const_mul] at h₁
  have h₂ := h.theta_integral hi (H := squareScale M (b-a))
    (by unfold squareScale; positivity)
    (fun x hx => ⟨scale_product (hb.value x hx) (hb.slope x hx), scale_square (hb.value x hx)⟩)
  apply le_of_mul_le_mul_left _ (show 0 < (b-a)^99 * (b-a)^50 by positivity)
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left h₁ (by positivity)).trans ?_
  rw [mul_left_comm _ (stretchCost C)]
  refine (mul_le_mul_of_nonneg_left h₂ (scale_costs hi.nonneg).1).trans_eq ?_
  rw [squareScale, thetaCost, show 600 = 99 + 50 + 451 by decide, pow_add, pow_add]
  ac_rfl

theorem error_integral (hi : Initial w u a b C) (hb : FlatBounds w a b M) {y z : ℝ}
    (hy : y ∈ Icc a b) (hz : z ∈ Icc a b) (hyz : y ≤ z) :
    (∫ x in y..z, dx X T x * |theta w X T x|) ≤ thetaCost C M * (b-a)^451 := by
  have ht : Continuous (theta w X T) := h.flux_smooth.primitive_continuous h.time
  have cj := (h.final.smooth.space_smooth.space T).continuous
  exact (intervalIntegral.integral_mono_interval hy.1 hyz hz.2
    (Eventually.of_forall fun x => mul_nonneg (h.jac_pos x).le (abs_nonneg _))
    ((cj.mul ht.abs).intervalIntegrable a b)).trans (h.weighted_theta hi hb)

end Window
end DeGregorio.Flat

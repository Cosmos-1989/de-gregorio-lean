module
public import DeGregorio.BandModulus

/-! # The continuous transform of a periodic Lipschitz function -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Flux.Test
open Line
variable {f : ℝ → ℝ} {P : ℝ} (h : Test f P)
include h

theorem band_periodic (b : ℝ) : Function.Periodic (band f b) (2*π) := by
  intro x
  unfold band
  apply intervalIntegral.integral_congr
  intro t _
  rw [delta,delta,show x+2*π-t = x-t+2*π by ring,add_right_comm x (2*π) t,
    h.periodic,h.periodic]

theorem transform_periodic : Function.Periodic (transform f) (2*π) := by
  intro x
  exact tendsto_nhds_unique (h.transform_limit _) ((h.transform_limit x).congr
    fun b => (h.band_periodic b x).symm)

theorem transform_bound (x : ℝ) : |transform f x| ≤ tailCost P + 2*P := by
  have ht := h.approximation x zero_lt_one
  rw [div_one] at ht
  have hb := h.regular.band_bound x zero_le_one
  rw [mul_one] at hb
  have he := (abs_add_le _ _).trans (add_le_add ht hb)
  rwa [sub_add_cancel] at he

theorem transform_modulus (x y : ℝ) (hxy : |x-y| ≤ 1) :
    |transform f x - transform f y| ≤ oscillationCost P * √|x-y| := by
  by_cases he : x = y
  · simp [he]
  let a := √|x-y|
  have ha := sqrt_pos.mpr (abs_pos.mpr (sub_ne_zero.mpr he))
  have hl := h.regular.middle_bound x y ha (sqrt_le_one.mpr hxy) (sq_sqrt (abs_nonneg _)).symm
  have hx := h.approximation x (inv_pos.mpr ha)
  have hy := h.approximation y (inv_pos.mpr ha)
  rw [div_inv_eq_mul] at hx hy
  have heq : transform f x - transform f y =
      (transform f x-band f a⁻¹ x) - (transform f y-band f a⁻¹ y) +
      (band f a⁻¹ x-band f a⁻¹ y) := by ring
  rw [heq,oscillationCost]
  exact (abs_add_le _ _).trans
    ((add_le_add ((abs_sub _ _).trans (add_le_add hx hy)) hl).trans_eq (by ring))

theorem transform_cont : Continuous (transform f) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  rw [ContinuousAt,tendsto_iff_norm_sub_tendsto_zero]
  have hc : Continuous (fun t : ℝ => oscillationCost P * √|t-x|) := by fun_prop
  have hh := hc.tendsto x
  simp only [sub_self,abs_zero,sqrt_zero,mul_zero] at hh
  apply squeeze_zero' (Eventually.of_forall fun t => norm_nonneg _) _ hh
  filter_upwards [Metric.ball_mem_nhds x zero_lt_one] with t ht
  rw [Metric.mem_ball,Real.dist_eq] at ht
  exact h.transform_modulus _ _ ht.le

theorem transform_half : Half (transform f) (oscillationCost P) := by
  have hp := h.nonneg
  have ht : 0 ≤ tailCost P := by unfold tailCost; positivity
  refine ⟨h.transform_cont,by unfold oscillationCost; positivity,
    fun x => (h.transform_bound x).trans ?_, h.transform_modulus⟩
  unfold oscillationCost
  linarith

end DeGregorio.Flux.Test

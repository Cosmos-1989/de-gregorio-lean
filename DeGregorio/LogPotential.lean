module
public import DeGregorio.WindowPrimitive

/-!
# Removing the cap in a logarithmic potential

On a fixed compact interval the absolute value of the logarithm
dominates its capped versions away from the single pole.
-/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Line

theorem log_shift (x l b : ℝ) :
    IntervalIntegrable (fun z => log (x-z)) volume l b := by
  have h : IntervalIntegrable log volume (x-l) (x-b) := intervalIntegral.intervalIntegrable_log'
  simpa only [sub_sub_cancel] using h.comp_sub_left x

theorem log_int {f : ℝ → ℝ} (hf : Continuous f) (x l b : ℝ) :
    IntervalIntegrable (fun z => f z * log (x-z)) volume l b := by
  simpa only [mul_comm] using ((log_shift x l b).mul_continuousOn hf.continuousOn)

theorem capped_abs {t a : ℝ} (ht : t ≠ 0) (ha : a ≤ 1) : |capped a t| ≤ |log t| := by
  rw [capped,← log_abs t]
  rcases le_total a |t| with h|h
  · rw [max_eq_right h]
  rw [max_eq_left h,abs_of_nonpos (log_nonpos ((abs_nonneg _).trans h) ha)]
  exact (neg_le_neg (log_le_log (abs_pos.mpr ht) h)).trans (neg_le_abs _)

theorem cutPot_limit {f : ℝ → ℝ} (hf : Continuous f) {l b : ℝ} (hb : l ≤ b) (x : ℝ) :
    Tendsto (fun a => cutPot f l b a x) (𝓝[>] 0) (𝓝 (pot f l b x)) := by
  unfold cutPot pot
  simp only [intervalIntegral.integral_of_le hb]
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le hb).mp (log_int hf x l b)
  refine tendsto_integral_filter_of_dominated_convergence (fun z => |f z * log (x-z)|)
    ?_ ?_ hi.integrable.abs ?_
  · filter_upwards [self_mem_nhdsWithin] with a ha
    exact (hf.mul ((capped_cont ha).comp (continuous_const.sub continuous_id))).aestronglyMeasurable
  · filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with a ha
    filter_upwards [ae_restrict_of_ae (volume.ae_ne x)] with z hz
    rw [norm_eq_abs,abs_mul,abs_mul]
    exact mul_le_mul_of_nonneg_left (capped_abs (sub_ne_zero.mpr hz.symm) ha.2) (abs_nonneg _)
  filter_upwards [ae_restrict_of_ae (volume.ae_ne x)] with z hz
  apply tendsto_const_nhds.congr'
  filter_upwards [Ioc_mem_nhdsGT (abs_pos.mpr (sub_ne_zero.mpr hz.symm))] with a ha
  rw [capped,max_eq_right ha.2,log_abs]

theorem pot_difference {f : ℝ → ℝ} (hf : Continuous f) {l b x y : ℝ}
    (hb : l ≤ b) (hx : x ≤ y) :
    Tendsto (fun a => ∫ t in x..y, window f l b a t) (𝓝[>] 0)
      (𝓝 (pot f l b y - pot f l b x)) := by
  apply ((cutPot_limit hf hb y).sub (cutPot_limit hf hb x)).congr'
  filter_upwards [self_mem_nhdsWithin] with a ha
  exact (window_primitive hf hb ha hx).symm

end DeGregorio.Line

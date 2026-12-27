module
public import DeGregorio.RayIdentity
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# The logarithm at coincident radii

In displacement coordinates the two logarithms differ by the
displacement. Their common singularity is locally integrable and
is killed by any differentiable factor vanishing at zero.
-/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Ray

def logGap (h : ℝ) := log (1-exp (-h))

theorem logGap_meas : Measurable logGap :=
  measurable_log.comp (show Continuous (fun h : ℝ => 1-exp (-h)) by fun_prop).measurable

theorem gap_pos_exp {h : ℝ} (hh : 0 < h) : 0 < 1 - exp (-h) :=
  sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos hh))

theorem logGap_reverse (h : ℝ) : logGap (-h) = h + logGap h := by
  by_cases hz : h = 0
  · simp [hz]
  have he : 1 - exp (-h) ≠ 0 := by
    intro h'
    have := (exp_injective ((sub_eq_zero.mp h').symm.trans exp_zero.symm))
    exact hz (neg_eq_zero.mp this)
  rw [logGap,logGap,neg_neg, ← log_neg_eq_log (1-exp h),
    show -(1-exp h) = exp h * (1-exp (-h)) by
      rw [exp_neg,mul_sub,mul_one,mul_inv_cancel₀ (exp_pos _).ne']; ring,
    log_mul (exp_pos _).ne' he,log_exp]

theorem logGap_bound {h : ℝ} (hh : 0 < h) : |logGap h| ≤ h + |log h| := by
  have hm : logGap h ≤ 0 :=
    log_nonpos (gap_pos_exp hh).le (sub_le_self _ (exp_pos _).le)
  have hn : log h ≤ h + logGap h := by
    rw [← logGap_reverse,logGap,neg_neg,← log_neg_eq_log (1-exp h),neg_sub]
    exact log_le_log hh (by linarith [add_one_le_exp h])
  rw [abs_of_nonpos hm]
  linarith only [hn,neg_le_abs (log h)]

theorem logGap_local {b : ℝ} (hb : 0 ≤ b) :
    IntervalIntegrable logGap volume 0 b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hb]
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le hb).mp
    ((continuous_id.intervalIntegrable (μ := volume) 0 b).add
      intervalIntegral.intervalIntegrable_log'.abs)
  refine hi.integrable.mono' logGap_meas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with h hh
  rw [norm_eq_abs]
  exact logGap_bound hh.1

theorem logGap_small :
    Tendsto (fun h : ℝ => logGap h * h) (𝓝[>] 0) (𝓝 0) := by
  have hc : Continuous (fun h : ℝ => h^2 + |h * log h|) :=
    (continuous_id.pow 2).add Real.continuous_mul_log.abs
  have ht : Tendsto (fun h : ℝ => h^2 + |h * log h|) (𝓝[>] 0) (𝓝 0) := by
    simpa using hc.continuousWithinAt (x := 0) (s := Ioi 0) |>.tendsto
  apply squeeze_zero_norm' _ ht
  filter_upwards [eventually_mem_nhdsWithin] with h hh
  have hp : 0 < h := hh
  rw [norm_eq_abs,abs_mul,abs_mul,abs_of_pos hp]
  nlinarith only [mul_le_mul_of_nonneg_right (logGap_bound hp) hp.le]

theorem logGap_cancellation {f : ℝ → ℝ} {d : ℝ} (hf : HasDerivAt f d 0) (hz : f 0 = 0) :
    Tendsto (fun h => f h * logGap h) (𝓝[>] 0) (𝓝 0) := by
  have ht := hf.tendsto_slope_zero_right.mul logGap_small
  rw [mul_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_mem_nhdsWithin] with h hh
  have hp : 0 < h := hh
  simp only [zero_add,hz,sub_zero,smul_eq_mul]
  field_simp

end DeGregorio.Ray

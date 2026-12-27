module
public import DeGregorio.HardyGradient
public import DeGregorio.FisherLimit

/-!
# The Hardy inequality with coefficient one

Use the integrated absolute derivative V in the boundary term.
This removes differentiability questions for |f| across its zero
set. All simple zeros together form an exceptional null set.
-/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Hardy
open Fisher

def weight (f : ℝ → ℝ) (t : ℝ) := |f t| / t^2
def start (f : ℝ → ℝ) (B : ℝ) := |deriv f 0| / B

variable {f : ℝ → ℝ} {B a b : ℝ}

theorem weight_cont (hf : SmoothDatum f) (ha : 0 < a) :
    ContinuousOn (weight f) (Icc a b) :=
  hf.1.continuous.abs.continuousOn.div (by fun_prop) (fun t ht => pow_ne_zero 2 (ha.trans_le ht.1).ne')

theorem rate_cont (hf : SmoothDatum f) (ha : 0 < a) :
    ContinuousOn (rate f) (Icc a b) := by
  have hc : Continuous (V f) := continuous_iff_continuousAt.mpr fun t => (V_deriv hf t).continuousAt
  exact (hf.derivative.1.continuous.abs.continuousOn.div continuousOn_id
      (fun t (ht : t ∈ Icc a b) => (ha.trans_le ht.1).ne')).sub
    (hc.continuousOn.div (by fun_prop) (fun t ht => pow_ne_zero 2 (ha.trans_le ht.1).ne'))

theorem rate_majorant (hf : SmoothDatum f) (hp : Flux.Profile f B) (hz : f 0 = 0)
    {t : ℝ} (ht : 0 < t) (hd : start f B ≤ t) (he : f t = 0 → deriv f t = 0) :
    weight f t + 2 * rate f t ≤ capped f B t := by
  have hr := (div_le_iff₀ hp.pos).mp hd
  have hs : |deriv f t| ≤ 2*B*t := by linarith only [slope_bound hp ht.le,hr]
  have hv := div_le_div_of_nonneg_right (V_lower hf hz ht.le) (sq_nonneg t)
  rw [weight,rate]
  linear_combination capped_young ht hs he + 2*hv

theorem window (hf : SmoothDatum f) (hp : Flux.Profile f B) (hz : f 0 = 0)
    (ha : 0 < a) (hd : start f B ≤ a) (hab : a ≤ b) :
    (∫ t in a..b, weight f t) ≤ (∫ t in a..b, capped f B t) + 2*(|deriv f 0| + B*a) := by
  have hi := (weight_cont (b := b) hf ha).intervalIntegrable_of_Icc (μ := volume) hab
  have hj := (rate_cont (b := b) hf ha).intervalIntegrable_of_Icc (μ := volume) hab
  have he := intervalIntegral.integral_mono_ae_restrict hab (hi.add (hj.const_mul 2))
    (capped_int hf.1.continuous hp.pos.le hab) (by
      filter_upwards [ae_restrict_mem measurableSet_Icc,ae_restrict_of_ae (zero_flat_ae hf)] with t ht h
      exact rate_majorant hf hp hz (ha.trans_le ht.1) (hd.trans ht.1) h)
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := q f)
    (fun t ht => q_deriv hf (ha.trans_le ((uIcc_of_le hab) ▸ ht : t ∈ Icc a b).1)) hj
  rw [intervalIntegral.integral_add hi (hj.const_mul 2),
    intervalIntegral.integral_const_mul,hh] at he
  have hn : 0 ≤ q f b := div_nonneg (V_pos f (ha.le.trans hab)) (ha.le.trans hab)
  linarith only [he,hn,q_upper hf hp ha]

theorem degenerate_int (hf : SmoothDatum f) (hp : Flux.Profile f B)
    (hz : f 0 = 0) (hs : deriv f 0 = 0) (hb : 0 ≤ b) :
    IntervalIntegrable (weight f) volume 0 b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hb]
  have hi : IntegrableOn (fun _ : ℝ => B) (Ioc 0 b) := integrableOn_const
  refine hi.mono' (show Measurable (weight f) from (hf.1.continuous.abs.measurable.div (measurable_id.pow_const 2))).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  have he := hp.taylor 0 x
  rw [hz,hs,zero_mul,sub_zero,sub_zero,sub_zero,sq_abs] at he
  rw [weight,norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ |f x| / x^2)]
  exact (div_le_iff₀ (sq_pos_of_pos hx.1)).mpr he

end DeGregorio.Hardy

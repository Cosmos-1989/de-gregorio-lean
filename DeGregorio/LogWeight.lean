module
public import DeGregorio.CoarseTrigger

/-! # Integrating the regularized reciprocal distance -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Crossing
open Fisher Material


def weight (Y r : ℝ) := Y/(1+Y*r)

variable {Y r W : ℝ}

theorem weight_nonneg (hy : 1 ≤ Y) (hr : 0 ≤ r) : 0 ≤ weight Y r :=
  div_nonneg (zero_le_one.trans hy) (add_nonneg zero_le_one
    (mul_nonneg (zero_le_one.trans hy) hr))

theorem clip_weight (hy : 1 ≤ Y) (hw : 1 ≤ W) (hr : 0 ≤ r) :
    min (Y*r) W ≤ 2*W*weight Y r*r := by
  have hp := zero_lt_one.trans_le hy
  have hw' := zero_lt_one.trans_le hw
  rw [weight,← mul_div_assoc,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith only [min_le_left (Y*r) W,le_mul_of_one_le_left (mul_nonneg hp.le hr) hw,
    mul_le_mul_of_nonneg_right (min_le_right (Y*r) W) (mul_nonneg hp.le hr)]

theorem weight_cont (hy : 1 ≤ Y) :
    ContinuousOn (weight Y) (Icc 0 π) := by
  have hp := zero_lt_one.trans_le hy
  exact continuousOn_const.div (continuousOn_const.add (continuousOn_const.mul continuousOn_id))
    (fun x hx => ne_of_gt (by have h := hx.1; change 0 < 1+Y*x; positivity))

theorem weight_int (hy : 1 ≤ Y) :
    IntegrableOn (weight Y) (Ioc 0 π) ∧ (∫ r in Ioc 0 π, weight Y r) ≤ 4*L Y := by
  have hp := zero_lt_one.trans_le hy
  have hc := weight_cont hy
  have hi := hc.intervalIntegrable_of_Icc (μ:=volume) pi_pos.le
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le pi_pos.le).mp hi,?_⟩
  rw [← intervalIntegral.integral_of_le pi_pos.le]
  have he := integral_le_boundary pi_pos.le (g:=fun t => log (1+Y*t)) hc (by
    intro t ht
    have h := ht.1
    refine ⟨_,((((hasDerivAt_id' t).const_mul Y).const_add 1).log
      (show 1+Y*t ≠ 0 by positivity)),?_⟩
    simp [weight])
  simp only [mul_zero,add_zero,log_one,sub_zero] at he
  have hl := log_le_log (by positivity : 0 < 1+Y*π) (show 1+Y*π ≤ 5*Y by
    linarith only [hy,mul_le_mul_of_nonneg_left pi_lt_four.le hp.le])
  rw [log_mul (by norm_num) hp.ne'] at hl
  unfold L
  linarith only [he,hl,log_nonneg hy,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<5)]

end DeGregorio.Crossing

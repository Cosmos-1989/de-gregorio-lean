module
public import DeGregorio.AbsoluteAction

/-! # The two end regimes of the discarded work -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Local
open Hardy Material Fisher


namespace Masked
variable {v f Q : ℝ → ℝ} {b B Y W S r : ℝ}
    (h : Masked f v B b) (hq : Limited Q W Y)
local notation "k" => start f B
include h

theorem small_ray (hr : r ∈ Ioc 0 k) : v r ≤ 2*|deriv f 0| * r := by
  have ht := h.taylor_abs hr.1.le
  rw [norm_eq_abs] at ht
  have hi := mul_le_mul_of_nonneg_left hr.2 h.profile.pos.le
  rw [start_eq h.profile] at hi
  linarith only [h.upper r,(abs_le.mp ht).2,mul_le_mul_of_nonneg_right hi hr.1.le]

include hq

theorem near_point (hr : r ∈ Ioc 0 k) :
    |action v Q r| ≤ 2560*|deriv f 0| *W*Y*r^(-(3/4):ℝ) := by
  have hp := hr.1
  have hs : √(√r) = r*r^(-(3/4):ℝ) := by
    rw [sqrt_eq_rpow,sqrt_eq_rpow,← rpow_mul hp.le]
    rw [show r*r^(-(3/4):ℝ) = r^(1:ℝ)*r^(-(3/4):ℝ) by rw [Real.rpow_one]]
    rw [← rpow_add hp]
    norm_num
  rw [action_eq,abs_mul,abs_of_nonneg (h.raw_nonneg _)]
  have he := div_le_div_of_nonneg_right (h.small_ray hr) (sq_nonneg r)
  refine (mul_le_mul he (hq.near hp) (abs_nonneg _) (by positivity)).trans_eq ?_
  rw [hs]
  field_simp
  ring

theorem near_action :
    Absolute (action v Q) (Ioc 0 k) (20480*|deriv f 0| *W*Y) := by
  have ha := start_nonneg f h.profile.pos
  obtain ⟨hi,he⟩ := quarter_integral ha
  refine (Absolute.of_bound (action_meas h.cont hq.cont) measurableSet_Ioc
    (hi.integrable.const_mul (2560*|deriv f 0| *W*Y)) (fun _ => h.near_point hq)).enlarge ?_
  rw [integral_const_mul,he]
  have hw := zero_lt_one.trans_le hq.cap
  have hy := zero_lt_one.trans_le hq.high
  have hs : √(√k) ≤ 2 := by
    rw [sqrt_le_iff,sqrt_le_iff]
    exact ⟨by norm_num,by norm_num,by linarith only [h.start_bound,h.size.2,pi_lt_four]⟩
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs
    (by norm_num : (0:ℝ) ≤ 4)) (by positivity : 0 ≤ 2560*|deriv f 0| *W*Y)).trans_eq (by ring)

theorem outer_action (hh : (∫ x in k..b, raw v x) ≤ Y) :
    Absolute (action v Q) (Ioc k b) (416*W*L Y*Y) := by
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le h.start_bound).mp h.outer_bound.1
  refine (Absolute.of_bound (action_meas h.cont hq.cont) measurableSet_Ioc
    (hi.integrable.const_mul (416*W*L Y)) ?_).enlarge ?_
  · intro r hr
    rw [action_eq,abs_mul,abs_of_nonneg (h.raw_nonneg r),mul_comm]
    exact mul_le_mul_of_nonneg_right (hq.whole ((start_nonneg f h.profile.pos).trans_lt hr.1))
      (h.raw_nonneg r)
  rw [integral_const_mul,← intervalIntegral.integral_of_le h.start_bound]
  have hw := zero_lt_one.trans_le hq.cap
  have hl := zero_lt_one.trans_le (Closure.one_log hq.high)
  exact mul_le_mul_of_nonneg_left hh (by positivity)

end Masked
end DeGregorio.Local

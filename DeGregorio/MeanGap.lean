module
public import DeGregorio.OmittedStrain

/-! # From a modulus of the strain to its difference from the running average -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Local
open Moment Material


def deviation (Q : ℝ → ℝ) (r : ℝ) := Q r - (∫ x in (0:ℝ)..r, Q x)/r
def action (v Q : ℝ → ℝ) (r : ℝ) := v r * endpoint Q r

variable {Q v : ℝ → ℝ} {W Y r b : ℝ}

theorem action_eq (v Q : ℝ → ℝ) (r : ℝ) : action v Q r = raw v r * deviation Q r := by
  rw [action,raw,endpoint,deviation]
  ring

theorem action_meas (hv : Continuous v) (hc : Continuous Q) : Measurable (action v Q) := by
  have hh : Continuous (fun r => ∫ x in (0:ℝ)..r, Q x) :=
    continuous_iff_continuousAt.mpr fun r => (intervalIntegral.integral_hasDerivAt_right
      (hc.intervalIntegrable 0 r) (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).continuousAt
  exact hv.measurable.mul ((hc.measurable.sub (hh.measurable.div measurable_id)).div
    (measurable_id.pow_const 2))

theorem deviation_le (hc : Continuous Q) (hr : 0 < r) (h : ∀ x ∈ Icc 0 r, |Q r-Q x| ≤ b) :
    |deviation Q r| ≤ b := by
  have he : deviation Q r = (∫ x in (0:ℝ)..r, Q r-Q x)/r := by
    rw [deviation,intervalIntegral.integral_sub intervalIntegrable_const
      (hc.intervalIntegrable _ _),intervalIntegral.integral_const,smul_eq_mul,sub_zero]
    field_simp
  rw [he,abs_div,abs_of_pos hr,div_le_iff₀ hr]
  apply (intervalIntegral.abs_integral_le_integral_abs hr.le).trans
  have hm := intervalIntegral.integral_mono_on hr.le
    ((continuous_const.sub hc).abs.intervalIntegrable (μ:=volume) (0:ℝ) r)
    (intervalIntegrable_const (c:=b)) h
  rwa [intervalIntegral.integral_const,smul_eq_mul,sub_zero,mul_comm r b] at hm

namespace Limited
variable (h : Limited Q W Y)
include h

theorem whole (hr : 0 < r) : |deviation Q r| ≤ 416*W*L Y := by
  apply deviation_le h.cont hr
  exact fun x _ => ((abs_sub _ _).trans (add_le_add (h.bound r) (h.bound x))).trans_eq (by ring)

theorem near (hr : 0 < r) : |deviation Q r| ≤ 1280*W*Y*√(√r) := by
  refine deviation_le h.cont hr fun x hx => (h.modulus r x).trans ?_
  have hw := zero_lt_one.trans_le h.cap
  have hy := zero_lt_one.trans_le h.high
  exact mul_le_mul_of_nonneg_left (sqrt_le_sqrt (sqrt_le_sqrt
    (by rw [abs_of_nonneg (sub_nonneg.mpr hx.2)]; exact sub_le_self r hx.1))) (by positivity)

end Limited
end DeGregorio.Local

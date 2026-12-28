module
public import DeGregorio.BasePowers

/-! # Integrating the first and second powers of the root strain -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Material


variable {Q : ℝ → ℝ} {T C b : ℝ}

theorem moment_interpolation (ht : 0 ≤ T) (hs : T ≤ 1) (hb : 1 ≤ b)
    (hc : ContinuousOn Q (Icc 0 T)) (hq : ∀ t ∈ Icc 0 T, 1 ≤ Q t)
    (h : (∫ t in (0:ℝ)..T, √(Q t^7)) ≤ C*b^189) :
    (∫ t in (0:ℝ)..T, Q t) ≤ (1+C)*b^54 ∧
    (∫ t in (0:ℝ)..T, Q t^2) ≤ (1+C)*b^108 := by
  have hp := zero_lt_one.trans_le hb
  have hm : ContinuousOn (fun t => √(Q t^7)) (Icc 0 T) := (hc.pow 7).sqrt
  have hi := hm.intervalIntegrable_of_Icc (μ:=volume) ht
  have ha : (∫ t in (0:ℝ)..T, b^189 + √(Q t^7)) ≤ (1+C)*b^189 := by
    rw [intervalIntegral.integral_add intervalIntegrable_const hi,
      intervalIntegral.integral_const,smul_eq_mul,sub_zero]
    linarith only [h,mul_le_mul_of_nonneg_right hs (pow_nonneg hp.le 189)]
  have hl : IntervalIntegrable (fun t => b^189 + √(Q t^7)) volume 0 T :=
    intervalIntegrable_const.add hi
  constructor
  · have hv := (intervalIntegral.integral_mono_on ht
      ((hc.intervalIntegrable_of_Icc ht).mul_const (b^135)) hl
      (fun t h' => (moment_split hb (hq t h')).1)).trans ha
    rw [intervalIntegral.integral_mul_const] at hv
    exact le_of_mul_le_mul_right (hv.trans_eq (by ring)) (pow_pos hp 135)
  have hv := (intervalIntegral.integral_mono_on ht
    (((hc.pow 2).intervalIntegrable_of_Icc ht).mul_const (b^81)) hl
    (fun t h' => (moment_split hb (hq t h')).2)).trans ha
  rw [intervalIntegral.integral_mul_const] at hv
  exact le_of_mul_le_mul_right (hv.trans_eq (by ring)) (pow_pos hp 81)

end DeGregorio.Material

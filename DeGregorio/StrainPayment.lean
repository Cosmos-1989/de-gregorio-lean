module
public import DeGregorio.StrainScale

/-! # The exponents 7/5 and 58/45 for the two radii -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.StrainTime

variable {X C R : ℝ}

theorem scaled_le (hx : 1 ≤ X) (hc : 0 ≤ C) {n k : ℕ} (hk : n ≤ k) :
    C*X^n ≤ C*X^k := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx hk) hc

namespace Curve
variable {V : ℝ → ℝ}
variable {Q P : ℝ → ℝ} {m T : ℝ} (h : Curve Q P m T)
include h

theorem overhead_le (ht : Q 0 + overhead m*T ≤ C) :
    1 + overhead m*T ≤ C ∧ log (Q 0) + overhead m*T ≤ C := by
  have hi := h.active 0 (left_mem_Icc.mpr h.time)
  constructor <;> linarith only [hi,ht,log_le_sub_one_of_pos (zero_lt_one.trans_le hi)]

theorem pressure_le (hx : 1 ≤ X) (hc : 1 ≤ C) (ht : Q 0 + overhead m*T ≤ C)
    (hp : (∫ s in (0:ℝ)..T, Q s^2) ≤ C*X^108) :
    (∫ s in (0:ℝ)..T, 1 + P s) ≤ 2*C*X^108 := by
  linarith only [h.pressure,ht,hp,le_mul_of_one_le_right (zero_le_one.trans hc)
    (show 1 ≤ X^108 from one_le_pow₀ hx)]

theorem first_le (hx : 1 ≤ X) (hc : 1 ≤ C) (ht : Q 0 + overhead m*T ≤ C)
    (hq : (∫ s in (0:ℝ)..T, Q s) ≤ C*X^54) :
    (∫ s in (0:ℝ)..T, first Q P s) ≤ 2*C*X^54 := by
  linarith only [h.first_integral,(h.overhead_le ht).2,hq,le_mul_of_one_le_right
    (zero_le_one.trans hc) (show 1 ≤ X^54 from one_le_pow₀ hx)]

theorem rough_cost (hx : 1 ≤ X) (hc : 1 ≤ C) (ht : Q 0 + overhead m*T ≤ C)
    (hq : (∫ s in (0:ℝ)..T, Q s) ≤ C*X^54) :
    (∫ s in (0:ℝ)..T, (1 + P s)*(X^135/Q s)) ≤ 2*C*X^189 := by
  have he (s) : (1+P s)*(X^135/Q s) = X^135*first Q P s := by unfold first; ring
  simp_rw [he,intervalIntegral.integral_const_mul]
  exact (mul_le_mul_of_nonneg_left (h.first_le hx hc ht hq)
    (by positivity : 0 ≤ X^135)).trans_eq (by ring)

theorem history_le (hv : ContinuousOn V (Icc 0 T)) (hn : ∀ v ∈ Icc 0 T, 0 ≤ V v)
    (hr : ∀ v ∈ Icc 0 T, Q v ≤ R) (hx : 1 ≤ X) (hc : 1 ≤ C)
    (ht : Q 0 + overhead m*T ≤ C) (hl : price m T R ≤ C)
    (hu : (∫ s in (0:ℝ)..T, V s) ≤ C*X^144) :
    (∫ s in (0:ℝ)..T, second Q P s * history Q V s) ≤ (C+C^2)*X^144 := by
  have hf := mul_le_mul hl hu (intervalIntegral.integral_nonneg h.time hn) (zero_le_one.trans hc)
  linarith only [h.weighted_history hv hn hr,(h.overhead_le ht).1,hf,
    le_mul_of_one_le_right (zero_le_one.trans hc) (show 1 ≤ X^144 from one_le_pow₀ hx)]

theorem improved_cost (hv : ContinuousOn V (Icc 0 T)) (hn : ∀ v ∈ Icc 0 T, 0 ≤ V v)
    (hr : ∀ v ∈ Icc 0 T, Q v ≤ R) (hx : 1 ≤ X) (hc : 1 ≤ C)
    (ht : Q 0 + overhead m*T ≤ C) (hl : price m T R ≤ C)
    (hq : (∫ s in (0:ℝ)..T, Q s) ≤ C*X^54)
    (hp : (∫ s in (0:ℝ)..T, Q s^2) ≤ C*X^108)
    (hu : (∫ s in (0:ℝ)..T, V s) ≤ C*X^144) :
    (∫ s in (0:ℝ)..T, (1 + P s)*inverseScale X Q V s) ≤ (6*C+C^2)*X^174 := by
  rw [h.scale_integral hv X]
  have he := h.second_integral.trans (h.overhead_le ht).1
  have hi := h.history_le hv hn hr hx hc ht hl hu
  have ha := (h.pressure_le hx hc ht hp).trans (scaled_le hx (by positivity) (show 108 ≤ 174 by decide))
  have hb := scaled_le hx (zero_le_one.trans hc) (show 162 ≤ 174 by decide)
  linarith only [ha,hb,mul_le_mul_of_nonneg_left he (show 0 ≤ X^162 by positivity),
    mul_le_mul_of_nonneg_left hi (show 0 ≤ X^30 by positivity),
    mul_le_mul_of_nonneg_left (h.first_le hx hc ht hq) (show 0 ≤ X^120 by positivity)]

end Curve
end DeGregorio.StrainTime

module
public import DeGregorio.CoarseTrigger
public import DeGregorio.TubeStatement

/-! # Logarithmic cost of the testing strip -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Material

def testConstant (C : ℝ) := 98304 * ((2*exp 1)^(5/2:ℝ)*(3*exp 1)) * C

namespace Scale
variable {C R a q b : ℝ} (k : Scale C R a)
include k

theorem log_le : L R ≤ R := by
  unfold L
  linarith only [log_le_sub_one_of_pos k.level]

theorem price_floor (hr : 8192*C ≤ R) (hq : 1 ≤ q) (hb : trial C R q ≤ 8192*b) :
    (R^4)⁻¹ ≤ b := by
  have hc := k.constant
  have hp := k.level
  have hl := k.log_pos
  unfold trial at hb
  rw [div_le_iff₀ (by positivity)] at hb
  have hd := mul_le_mul hr (pow_le_pow_left₀ hl.le k.log_le 2) (sq_nonneg _) hp.le
  have h₁ : 0 ≤ b := by
    by_contra! he
    have hv := mul_neg_of_neg_of_pos (show 8192*b < 0 by linarith)
      (show 0 < C*R*L R^2 by positivity)
    linarith
  rw [← one_div,div_le_iff₀ (by positivity)]
  linarith only [hb,hq,mul_le_mul_of_nonneg_right hd (mul_nonneg h₁ hp.le)]

theorem test_price (hr : 8192*C ≤ R) (hq : 1 ≤ q) (hb : trial C R q ≤ 8192*b) :
    2*Tube.factor (Tube.steps b)*q ≤ testConstant C * L R^3 * R * b := by
  have hc := k.constant
  have hp := k.level
  have hl := k.log_pos
  have ht := Tube.steps_log (by linarith [k.big] : 1 ≤ R) (k.price_floor hr hq hb)
  have hs : (Tube.steps b : ℝ)+1 ≤ 6*L R := by
    unfold L
    linarith only [ht,log_nonneg (by linarith [k.big] : 1 ≤ R)]
  have hq' := zero_le_one.trans hq
  have hpos := k.trial_pos hq
  have hb' : 0 ≤ b := by linarith only [hpos,hb]
  unfold trial at hb
  rw [div_le_iff₀ (by positivity)] at hb
  let E := (2*exp 1)^(5/2:ℝ)*(3*exp 1)
  have hv : 0 < E := by unfold E; positivity
  have hk : Tube.factor (Tube.steps b) = E*((Tube.steps b : ℝ)+1) := by
    unfold E Tube.factor
    ring
  rw [hk]
  change _ ≤ 98304 * E * C * L R ^ 3 * R * b
  have hh := mul_le_mul hs hb hq' (by positivity)
  linarith only [mul_le_mul_of_nonneg_left hh hv.le]

end Scale
end DeGregorio.Material

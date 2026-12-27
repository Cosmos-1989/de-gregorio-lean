module
public import DeGregorio.StrainLookback

/-! # A radius adapted to the two weighted time estimates -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.StrainTime

/- With R = X^135, multiplying the history summand by the square
of the last summand gives exactly R² H / q⁴. This replaces the
fractional powers in the improved radius by a sum. -/
def scale (X q H : ℝ) := 1 + X^162/q^2 + X^30*H/q^2 + X^120/q

def inverseScale (X : ℝ) (Q V : ℝ → ℝ) (s : ℝ) :=
  scale X (Q s) (history Q V s)

theorem scale_bounds {X q H : ℝ} (hx : 1 ≤ X) (hq : 1 ≤ q) (hh : 1 ≤ H) :
    let N := scale X q H
    1 ≤ N ∧ X^162 ≤ N*q^2 ∧ H ≤ N*q^2 ∧ X^270*H ≤ N^3*q^4 := by
  let N := scale X q H
  have hp := zero_lt_one.trans_le hq
  have hk := zero_lt_one.trans_le hh
  have hu : 1 ≤ N := by
    unfold N scale
    exact ((le_add_of_nonneg_right (by positivity)).trans
      (le_add_of_nonneg_right (by positivity))).trans (le_add_of_nonneg_right (by positivity))
  have ha' : 0 ≤ X^162/q^2 := by positivity
  have hb' : 0 ≤ X^30*H/q^2 := by positivity
  have hc' : 0 ≤ X^120/q := by positivity
  have ha : X^162/q^2 ≤ N := by unfold N scale; linarith only [hb',hc']
  have hb : X^30*H/q^2 ≤ N := by unfold N scale; linarith only [ha',hc']
  have hc : X^120/q ≤ N := by unfold N scale; linarith only [ha',hb']
  have he := (div_le_iff₀ (sq_pos_of_pos hp)).mp hb
  refine ⟨hu,(div_le_iff₀ (sq_pos_of_pos hp)).mp ha,
    (le_mul_of_one_le_left hk.le (one_le_pow₀ hx)).trans he,?_⟩
  have hf := pow_le_pow_left₀ (show 0 ≤ X^120 by positivity) ((div_le_iff₀ hp).mp hc) 2
  have hn := zero_lt_one.trans_le hu
  have hg := mul_le_mul he hf (by positivity) (by positivity)
  exact (show X^270*H = X^30*H*(X^120)^2 by ring).le.trans
    (hg.trans_eq (by change N*q^2*(N*q)^2 = N^3*q^4; ring))

theorem scale_identity (X q H p : ℝ) :
    (1+p) * scale X q H = (1+p) + X^162*((1+p)/q^2) +
      X^30*((1+p)/q^2*H) + X^120*((1+p)/q) := by
  unfold scale
  ring

namespace Curve
variable {V : ℝ → ℝ}
variable {Q P : ℝ → ℝ} {m T : ℝ} (h : Curve Q P m T)
include h

theorem scale_cont (hv : ContinuousOn V (Icc 0 T)) (X : ℝ) :
    ContinuousOn (inverseScale X Q V) (Icc 0 T) := by
  have hq := h.continuous
  have hn : ∀ t ∈ Icc 0 T, Q t ≠ 0 := fun t ht => (h.positive t ht).ne'
  have hp : ∀ t ∈ Icc 0 T, Q t^2 ≠ 0 := fun t ht => pow_ne_zero _ (hn t ht)
  exact ((continuousOn_const.add (continuousOn_const.div (hq.pow 2) hp)).add
    ((continuousOn_const.mul (h.history_cont hv)).div (hq.pow 2) hp)).add
    (continuousOn_const.div hq hn)

theorem scale_integral (hv : ContinuousOn V (Icc 0 T)) (X : ℝ) :
    (∫ s in (0:ℝ)..T, (1 + P s)*inverseScale X Q V s) =
      (∫ s in (0:ℝ)..T, 1+P s) + X^162*(∫ s in (0:ℝ)..T, second Q P s) +
      X^30*(∫ s in (0:ℝ)..T, second Q P s*history Q V s) + X^120*(∫ s in (0:ℝ)..T, first Q P s) := by
  have hi : IntervalIntegrable (fun s => 1+P s) volume 0 T :=
    (continuousOn_const.add h.cont).intervalIntegrable_of_Icc h.time
  have hj := (h.second_cont.intervalIntegrable_of_Icc (μ:=volume) h.time).const_mul (X^162)
  have hk : IntervalIntegrable (fun s => X^30*(second Q P s*history Q V s)) volume 0 T :=
    ((h.second_cont.mul (h.history_cont hv)).intervalIntegrable_of_Icc h.time).const_mul _
  have hl := (h.first_cont.intervalIntegrable_of_Icc (μ:=volume) h.time).const_mul (X^120)
  simp only [inverseScale,scale_identity]
  change (∫ s in (0:ℝ)..T, 1+P s+X^162*second Q P s+
    X^30*(second Q P s*history Q V s)+X^120*first Q P s) = _
  rw [intervalIntegral.integral_add ((hi.add hj).add hk) hl,
    intervalIntegral.integral_add (hi.add hj) hk,intervalIntegral.integral_add hi hj]
  simp only [intervalIntegral.integral_const_mul]

end Curve
end DeGregorio.StrainTime

module
public import DeGregorio.InverseCube

/-! # Counting the comparison cost in the two error weights -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Local
open Material Closure


def fee (C : ℝ) := 16+6144*C^2

def multiplicity (n : ℕ) := 44*(n:ℝ)*((n:ℝ)-1)

theorem multiplicity_nn (n : ℕ) : 0 ≤ multiplicity n := by
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · simp [multiplicity]
  exact mul_nonneg (by positivity) (sub_nonneg.mpr (by exact_mod_cast hn))

theorem fee_nn (C : ℝ) : 0 ≤ fee C := by unfold fee; positivity

theorem length_ge : 1 ≤ 8*π := by linarith only [pi_gt_three]

theorem applied_cost {r a v : ℝ} (hr : 1 ≤ r) (ha : 1 ≤ a) (hv : 0 ≤ v) (C : ℝ) :
    Scale.terminalCost r 1 (4*C*L r) v (2*a) (8*π) ≤ fee C * Closure.error r a v := by
  have hp := zero_lt_one.trans_le hr
  have h₁ := zero_lt_one.trans_le ha
  have hl := one_log hr
  have hl' := zero_lt_one.trans_le hl
  have hc := coarse_one hr
  have ho : r^(2/1000:ℝ) * a ≤ Closure.error r a v := by
    refine le_trans ?_ (error_le_left hr hv _)
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hl)) h₁.le
  have hn := (one_le_mul_of_one_le_of_one_le hc ha).trans (error_le_left hr hv _)
  have h₂ : 1+3/2*(log (8*π)+4*log r) ≤ 64*L r := by
    unfold L
    linarith only [log_le_sub_one_of_pos (by positivity : (0:ℝ) < 8*π),pi_lt_four,log_nonneg hr]
  have h₃ : L r^2*(1+3/2*(log (8*π)+4*log r)) ≤ 64*L r^8 := by
    linarith only [mul_le_mul_of_nonneg_left h₂ (sq_nonneg (L r)),
      pow_le_pow_right₀ hl (by decide : 3 ≤ 8)]
  have h₄ : 6*(4*C*L r)^2*r^(-(1/2000):ℝ)*v*(1+3/2*(log (8*π)+4*log r))
      ≤ 6144*C^2*Closure.error r a v := by
    have ht := mul_le_mul_of_nonneg_left (error_le_right hr h₁.le v)
      (show (0:ℝ) ≤ 6144*C^2 by positivity)
    refine le_trans ?_ ht
    unfold thin
    linear_combination (96*C^2*r^(-(1/2000):ℝ)*v)*h₃
  unfold Scale.terminalCost fee
  linarith only [ho,hn,h₄]

end DeGregorio.Local

module
public import DeGregorio.AdaptiveStrip

/-! # The cost of using the enlarged interval at every radius -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Boost
open Material StrainTime Flow


def testing := (2*exp 1)^(5/2:ℝ)*(3*exp 1)

theorem testing_pos : 0 < testing := by unfold testing; positivity

variable {R b γ N G : ℝ}

theorem factor_price (hr : 1 ≤ R) (hs : (R^4)⁻¹ ≤ b) :
    2*Tube.factor (Tube.steps b) ≤ 12*testing*L R := by
  have hh : (Tube.steps b : ℝ)+1 ≤ 6*L R := by
    unfold L
    linarith only [Tube.steps_log hr hs,log_nonneg hr]
  have hf : Tube.factor (Tube.steps b) = testing*((Tube.steps b : ℝ)+1) := by
    unfold testing Tube.factor
    ring
  rw [hf]
  linarith only [mul_le_mul_of_nonneg_left hh testing_pos.le]

theorem test_charge (hr : 1 ≤ R) (hs : (R^4)⁻¹ ≤ b)
    (hg : 0 < γ) (hh : 1 ≤ 512*(G*L R^3)^2*N*b) :
    Tube.cost b γ ≤ 6144*testing*G^2/√γ * L R^7 * N := by
  have hp := zero_lt_one.trans_le hr
  have hb : 0 < b := lt_of_lt_of_le (by positivity) hs
  have hl : 0 < L R := zero_lt_one.trans_le (le_add_of_nonneg_right (log_nonneg hr))
  have ht := testing_pos
  have he := mul_le_mul_of_nonneg_left hh (show 0 ≤ 12*testing*L R by positivity)
  rw [Tube.cost,div_le_iff₀ (by positivity)]
  refine (factor_price hr hs).trans ?_
  calc
    _ ≤ 12*testing*L R*(512*(G*L R^3)^2*N*b) := by rwa [mul_one] at he
    _ = _ := by field_simp; ring

end DeGregorio.Boost

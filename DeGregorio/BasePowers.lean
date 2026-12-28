module
public import DeGregorio.MomentCost

/-! # Power interpolation on the one hundred and thirty-fifth root scale -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Material


def base (R : ℝ) := R^(1/135:ℝ)

variable {R q b : ℝ}

theorem base_one (hr : 1 ≤ R) : 1 ≤ base R :=
  one_le_rpow hr (by norm_num)

theorem base_eq (hr : 1 ≤ R) : base R ^ 135 = R := by
  rw [base,← rpow_mul_natCast (zero_le_one.trans hr)]
  norm_num

theorem size_eq (hr : 1 ≤ R) : size R = L R^3 * base R^54 := by
  rw [size,mul_comm,base,← rpow_mul_natCast (zero_le_one.trans hr)]
  norm_num

theorem base_pow (hr : 1 ≤ R) (n : ℕ) : base R^n = R^((n:ℝ)/135) := by
  rw [base,← rpow_mul_natCast (zero_le_one.trans hr)]
  congr 1
  ring

theorem moment_split (hb : 1 ≤ b) (hq : 1 ≤ q) :
    q*b^135 ≤ b^189 + √(q^7) ∧ q^2*b^81 ≤ b^189 + √(q^7) := by
  have hp := zero_lt_one.trans_le hb
  have hv := zero_lt_one.trans_le hq
  rcases le_total q (b^54) with h|h
  · have hi := mul_le_mul_of_nonneg_right h (pow_nonneg hp.le 135)
    have hj := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hv.le h 2) (pow_nonneg hp.le 81)
    constructor <;> linarith only [hi,hj,sqrt_nonneg (q^7)]
  apply And.intro
  · apply le_trans _ (le_add_of_nonneg_left (by positivity))
    rw [le_sqrt (by positivity) (by positivity),mul_pow]
    convert mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h 5) (sq_nonneg q) using 1 <;> ring
  apply le_trans _ (le_add_of_nonneg_left (by positivity))
  rw [le_sqrt (by positivity) (by positivity),mul_pow]
  convert mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h 3)
    (pow_nonneg hv.le 4) using 1 <;> ring

end DeGregorio.Material

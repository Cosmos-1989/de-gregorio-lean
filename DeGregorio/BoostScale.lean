module
public import DeGregorio.HolderModulus

/-! # The improved spatial scale at a zero -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Boost
open Material Fisher Moment


def speed (R V r : ℝ) := √(R*√V)*rho r

def intensity (W S : ℝ) (n : ℕ) := 1056*(amplitude W n+4*S)

variable {W S V R r : ℝ} {n : ℕ}

theorem speed_nn (R V r : ℝ) : 0 ≤ speed R V r :=
  mul_nonneg (sqrt_nonneg _) (rho_nn _)

theorem speed_four (hr : 0 ≤ R) (hv : 0 ≤ V) (hd : 0 ≤ r) :
    speed R V r ^ 4 = R^2*V*r^3 := by
  rw [speed,mul_pow,rho_four hd,show (4:ℕ) = 2*2 by decide,pow_mul,
    sq_sqrt (by positivity),mul_pow,sq_sqrt hv]

theorem intensity_one (hS : 0 ≤ S) (W : ℝ) (n : ℕ) : 1 ≤ intensity W S n := by
  unfold intensity
  linarith only [hS,amplitude_one W n]

theorem boost_factor (hr : 1 ≤ R) (hv : 1 ≤ V) (hS : 0 ≤ S) :
    1056*(√(amplitude W n * L R * √V * R)+4*S)*rho r*log R ≤
      intensity W S n*L R^2 * speed R V r := by
  have hl := log_nonneg hr
  have hl' : 1 ≤ L R := le_add_of_nonneg_right hl
  have he := one_le_mul_of_one_le_of_one_le (amplitude_one W n) hl'
  have hp := zero_lt_one.trans_le he
  have hs := one_le_mul_of_one_le_of_one_le hr (show 1 ≤ √V by
    rw [le_sqrt zero_le_one (zero_le_one.trans hv)]; simpa)
  have hq : 1 ≤ √(R*√V) := by rw [le_sqrt zero_le_one (zero_le_one.trans hs)]; simpa
  have ha : √(amplitude W n*L R) ≤ amplitude W n*L R := by
    rw [sqrt_le_iff]; exact ⟨hp.le,by nlinarith only [he]⟩
  have hb : √(amplitude W n*L R*√V*R)+4*S ≤ (amplitude W n+4*S)*L R*√(R*√V) := by
    rw [mul_assoc, mul_comm (√V),sqrt_mul hp.le]
    linarith only [mul_le_mul_of_nonneg_right ha (sqrt_nonneg (R*√V)),
      le_mul_of_one_le_right hS (one_le_mul_of_one_le_of_one_le hl' hq)]
  have hn := rho_nn r
  have hm := mul_le_mul (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 1056)) hn)
    (show log R ≤ L R by unfold L; linarith only) hl (by
      have := zero_lt_one.trans_le (amplitude_one W n)
      have := zero_lt_one.trans_le hl'
      positivity)
  exact hm.trans_eq (by unfold intensity speed; ring)

end DeGregorio.Boost

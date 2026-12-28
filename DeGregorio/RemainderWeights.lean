module
public import DeGregorio.QuietSaving
public import DeGregorio.ComparisonScales

/-! # Absorbing the thin and comparable regimes on a common scale -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Closure
open Fisher Material Crossing


def coarse (r : ℝ) := r^(2/1000:ℝ) * L r^8
def thin (r : ℝ) := r^(-(1/2000):ℝ) * L r^8
def error (r a v : ℝ) := coarse r * a + thin r * v

variable {r a v : ℝ}

theorem coarse_one (hr : 1 ≤ r) : 1 ≤ coarse r :=
  one_le_mul_of_one_le_of_one_le (one_le_rpow hr (by norm_num)) (one_le_pow₀ (one_log hr))

theorem thin_nonneg (hr : 1 ≤ r) : 0 ≤ thin r := by
  have := zero_lt_one.trans_le hr
  unfold thin
  positivity

theorem error_le_left (hr : 1 ≤ r) (hv : 0 ≤ v) (a : ℝ) :
    coarse r*a ≤ error r a v := le_add_of_nonneg_right (mul_nonneg (thin_nonneg hr) hv)

theorem error_le_right (hr : 1 ≤ r) (ha : 0 ≤ a) (v : ℝ) :
    thin r*v ≤ error r a v :=
  le_add_of_nonneg_left (mul_nonneg (zero_le_one.trans (coarse_one hr)) ha)

theorem coarse_fine (hr : 1 ≤ r) : coarse r * fineSize r ≤ cost r := by
  have hp := zero_lt_one.trans_le hr
  rw [coarse,fineSize,mul_mul_mul_comm,← rpow_add hp,← pow_add]
  exact mul_le_mul (rpow_le_rpow_of_exponent_le hr (by norm_num : (2/1000+134/135:ℝ) ≤ 1999/2000))
    (pow_le_pow_right₀ (one_log hr) (by decide : 8+50 ≤ 100)) (pow_nonneg (zero_le_one.trans (one_log hr)) _) (by positivity)

theorem thin_final (hr : 1 ≤ r) : thin r * finalSize r ≤ cost r := by
  have hp := zero_lt_one.trans_le hr
  rw [thin,finalSize,mul_mul_mul_comm,← rpow_add_one hp.ne',← pow_add]
  exact mul_le_mul (rpow_le_rpow_of_exponent_le hr (by norm_num : (-(1/2000)+1:ℝ) ≤ 1999/2000))
    (pow_le_pow_right₀ (one_log hr) (by decide : 8+50 ≤ 100)) (pow_nonneg (zero_le_one.trans (one_log hr)) _) (by positivity)

theorem mass_fine (r : ℝ) (hr : 1 ≤ r) : size r ≤ fineSize r := by
  have hp := zero_lt_one.trans_le hr
  exact mul_le_mul (rpow_le_rpow_of_exponent_le hr (by norm_num : (2/5:ℝ) ≤ 134/135))
    (pow_le_pow_right₀ (one_log hr) (by decide : 3 ≤ 50))
    (pow_nonneg (zero_le_one.trans (one_log hr)) _) (by positivity)

theorem error_product (hr : 1 ≤ r) (hv : 0 ≤ v) {m : ℝ} (hm : m^2 ≤ a) :
    L r^2*m*√v ≤ error r a v := by
  have hp := zero_lt_one.trans_le hr
  have hl := one_log hr
  have hg := one_le_rpow hr (by norm_num : (0:ℝ) ≤ 2/1000 + -(1/2000))
  rw [rpow_add hp] at hg
  have hd : L r^4 ≤ coarse r * thin r := by
    rw [coarse,thin,mul_mul_mul_comm,← pow_add]
    exact (pow_le_pow_right₀ hl (by decide : 4 ≤ 8+8)).trans
      (le_mul_of_one_le_left (by positivity) hg)
  have hc := zero_lt_one.trans_le (coarse_one hr)
  have ha := (sq_nonneg m).trans hm
  have hb := thin_nonneg hr
  apply le_of_sq_le_sq _ (add_nonneg (mul_nonneg hc.le ha) (mul_nonneg hb hv))
  rw [mul_pow,mul_pow,sq_sqrt hv,← pow_mul,show (2:ℕ)*2=4 from rfl]
  have hh := mul_le_mul (mul_le_mul hd hm (sq_nonneg _) (mul_nonneg hc.le hb))
    le_rfl hv (by positivity)
  linarith only [hh,sq_nonneg (coarse r*a),sq_nonneg (thin r*v),
    mul_nonneg (mul_nonneg hc.le ha) (mul_nonneg hb hv)]

end DeGregorio.Closure

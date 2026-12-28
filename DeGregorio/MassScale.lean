module
public import DeGregorio.FineBand
public import DeGregorio.CoarseTrigger

/-! # Choice of the two-fifths scale and a fixed inner cutoff -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Material

def cutoff (R : ℝ) := (R^10)⁻¹
def size (R : ℝ) := R^(2/5:ℝ) * L R^3

variable {R H B : ℝ}

theorem cutoff_fine (hr : 1024 ≤ R) : Fine R (cutoff R) := by
  have hp : 0 < R := by linarith
  have h₁ : 1 ≤ R := by linarith
  have hb : R ≤ R^10 := le_self_pow₀ h₁ (by decide)
  unfold cutoff
  refine ⟨hp.le,by positivity,?_,?_⟩
  · rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hs : √(R^10) = R^5 := by
    rw [show R^10 = (R^5)^2 by ring,sqrt_sq (by positivity)]
  rw [sqrt_inv,hs,← div_eq_mul_inv,div_le_one (by positivity)]
  have hu : 32768 ≤ R^4 := (by norm_num : (32768:ℝ) ≤ 1024^4).trans
    (pow_le_pow_left₀ (by norm_num) hr 4)
  rw [pow_succ]
  exact mul_le_mul_of_nonneg_right hu hp.le

theorem cutoff_lip (hr : 1024 ≤ R) (he : 32*B ≤ R) : 32*B*cutoff R ≤ 1 := by
  have hp : 0 < R := by linarith
  rw [cutoff,← div_eq_mul_inv,div_le_one (by positivity)]
  exact he.trans (le_self_pow₀ (by linarith) (by decide))

theorem cutoff_log (R : ℝ) : log (cutoff R) = -10*log R := by
  rw [cutoff,log_inv,log_pow]
  norm_num

theorem log_le_size (hr : 1 ≤ R) : L R ≤ size R := by
  have hv : 1 ≤ L R := le_add_of_nonneg_right (log_nonneg hr)
  have hu : 1 ≤ R^(2/5:ℝ) := one_le_rpow hr (by norm_num)
  exact (le_self_pow₀ hv (by decide : 3 ≠ 0)).trans
    (le_mul_of_one_le_left (by positivity) hu)

theorem size_one (hr : 1 ≤ R) : 1 ≤ size R :=
  (le_add_of_nonneg_right (log_nonneg hr)).trans (log_le_size hr)

theorem powers (hr : 1 ≤ R) (hh : 1 ≤ H) :
    H*L R^3 ≤ H*size R ∧ (H*L R^3)^2*R^2 ≤ (H*size R)^5 := by
  have hp := zero_lt_one.trans_le hr
  have hl : 1 ≤ L R := le_add_of_nonneg_right (log_nonneg hr)
  have h₁ : 1 ≤ R^(2/5:ℝ) := one_le_rpow hr (by norm_num)
  have h₂ : 1 ≤ H*L R^3 := one_le_mul_of_one_le_of_one_le hh (one_le_pow₀ hl)
  rw [show H*size R = H*L R^3*R^(2/5:ℝ) by unfold size; ring]
  refine ⟨le_mul_of_one_le_right (zero_le_one.trans h₂) h₁,?_⟩
  have he : (R^(2/5:ℝ))^5 = R^2 := by
    rw [← rpow_mul_natCast hp.le]
    norm_num
  rw [mul_pow (H*L R^3) (R^(2/5:ℝ)),he]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h₂ (by decide)) (sq_nonneg R)

end DeGregorio.Material

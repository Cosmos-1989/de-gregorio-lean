module
public import DeGregorio.BasePowers
public import DeGregorio.SobolevStatement

/-! # A scale adapted to the square root of the mass -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Material
open Fisher


variable {M R K₀ K₁ c S : ℝ} {f : ℝ → ℝ}

theorem sixth (hm : 0 ≤ M) (hr : 1 ≤ R) :
    √(M*R) ≤ R^(17/30:ℝ)*(1+M^3/R^(2/5:ℝ)) := by
  have hp := zero_lt_one.trans_le hr
  let y := √(M*R) / R^(17/30:ℝ)
  have hy : y ≤ 1+y^6 := by
    rcases le_total y 1 with h|h
    · exact h.trans (le_add_of_nonneg_right (by positivity))
    exact (le_self_pow₀ h (by decide : 6 ≠ 0)).trans (le_add_of_nonneg_left zero_le_one)
  have he : (R^(17/30:ℝ))^6 = R^3*R^(2/5:ℝ) := by
    rw [← rpow_mul_natCast hp.le,← rpow_natCast R 3,← rpow_add hp]
    norm_num
  have hv : y^6 = M^3/R^(2/5:ℝ) := by
    unfold y
    rw [div_pow,he,
      show √(M*R)^6 = (√(M*R)^2)^3 by ring,sq_sqrt (by positivity),mul_pow]
    field_simp
  rw [hv] at hy
  rw [mul_comm (R^(17/30:ℝ)),← div_le_iff₀ (by positivity)]
  exact hy

def growth (S : ℝ) := 2+4*π*S
def smallHeight (R : ℝ) := R^(17/30:ℝ)
def integrand (R : ℝ) (w : Field) (t : ℝ) := 1 + mass (w t)^3/R^(2/5:ℝ)

theorem height_budget (g : LevelBounds f c S K₀ K₁)
    (hr : 1 ≤ R) (he : level f c K₀ K₁ ≤ R) :
    1+supNorm f ≤ growth S * smallHeight R * (1+mass f^3/R^(2/5:ℝ)) := by
  have hs := g.data.S_nonneg
  have hl : 1+budget f (curvature f) c ≤ R := by linarith only [g.funds,hs,he]
  have hu := g.data.sup_le_variation.trans (g.data.variation_period.trans
    (add_le_add (sqrt_le_sqrt (mul_le_mul_of_nonneg_left hl (mass_pos f).le)) le_rfl))
  have h₁ : 1 ≤ R^(17/30:ℝ) := one_le_rpow hr (by norm_num)
  have hm := mass_pos f
  have hp := zero_lt_one.trans_le hr
  have h₂ : 1 ≤ 1+mass f^3/R^(2/5:ℝ) := le_add_of_nonneg_right (by positivity)
  have h₃ := le_mul_of_one_le_right (show 0 ≤ 1+4*π*S by positivity) (one_le_mul_of_one_le_of_one_le h₁ h₂)
  unfold growth smallHeight
  linarith only [hu,sixth hm.le hr,h₃]

end DeGregorio.Material

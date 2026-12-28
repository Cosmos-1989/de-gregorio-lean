module
public import DeGregorio.ActivityRate

/-! # The rough and final scales for the full signed moments -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Crossing
open Fisher Material


def finalSize (R : ℝ) := R*L R^50

def Sufficient (P : ℝ → ℝ) :=
  ∀ x, 1 ≤ x → x*L x ≤ P x ∧ size x ≤ P x

theorem suffices_scale {q : ℝ} {p : ℕ} (hq : 1 ≤ q) (hp : 3 ≤ p) :
    Sufficient (fun x => x^q*L x^p) := by
  intro x hx
  have hl : 1 ≤ L x := le_add_of_nonneg_right (log_nonneg hx)
  have h₀ := zero_lt_one.trans_le hx
  have h₁ : x ≤ x^q := by simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hx hq
  have h₂ : x^(2/5:ℝ) ≤ x^q := rpow_le_rpow_of_exponent_le hx (by linarith)
  have h₃ : L x ≤ L x^p := by
    simpa only [pow_one] using pow_le_pow_right₀ hl (by omega : 1 ≤ p)
  exact ⟨mul_le_mul h₁ h₃ (zero_le_one.trans hl) (by positivity),
    mul_le_mul h₂ (pow_le_pow_right₀ hl hp) (pow_nonneg (zero_le_one.trans hl) _) (by positivity)⟩

theorem rough_scale : Sufficient roughSize :=
  suffices_scale (by norm_num : (1:ℝ) ≤ 16/15) (by decide : 3 ≤ (18:ℕ))

theorem final_scale : Sufficient finalSize := by
  simpa only [rpow_one] using! suffices_scale (le_refl (1:ℝ)) (by decide : 3 ≤ (50:ℕ))

theorem fine_le_final (R : ℝ) (hr : 1 ≤ R) : fineSize R ≤ finalSize R := by
  have hl : 1 ≤ L R := le_add_of_nonneg_right (log_nonneg hr)
  have he := rpow_le_rpow_of_exponent_le hr (by norm_num : (134/135:ℝ) ≤ 1)
  rw [rpow_one] at he
  exact mul_le_mul_of_nonneg_right he (pow_nonneg (zero_le_one.trans hl) _)

end DeGregorio.Crossing

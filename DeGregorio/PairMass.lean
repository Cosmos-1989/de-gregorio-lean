module
public import DeGregorio.WeightedFlux
public import DeGregorio.LogPart

/-!
# The separation marginal

Both the near-diagonal majorant and the logarithmic subtraction are
uniform over profiles with a common derivative Lipschitz bound.
-/

@[expose] public section
noncomputable section
open Real Set MeasureTheory
namespace DeGregorio.Flux

def mass (f : ℝ → ℝ) (r : ℝ) := ∫ x in (0 : ℝ)..2*π, pair f r x
def logCoeff (f : ℝ → ℝ) := (∑' a, slope f a ^ 2) / 6
def massCost (B : ℝ) := (B * (2*π))^2 / 6 + fluxCost 1 B

theorem one_test : Test (fun _ => 1) 1 :=
  ⟨continuous_const, fun _ => rfl, zero_le_one, fun _ => by simp,
    fun x y => by simp [abs_nonneg]⟩

theorem mass_eq (f : ℝ → ℝ) : mass f = moment f (fun _ => 1) := by
  funext r
  simp only [mass, moment, one_mul]

theorem logCoeff_eq (f : ℝ → ℝ) : logCoeff f = mainTerm f (fun _ => 1) := by
  simp only [mainTerm, coefficient, logCoeff, one_mul]

theorem mass_nonneg (f : ℝ → ℝ) (r : ℝ) : 0 ≤ mass f r :=
  intervalIntegral.integral_nonneg two_pi_pos.le (fun x _ => pair_nonneg f r x)

theorem mass_cont {f : ℝ → ℝ} (hf : Continuous f) : Continuous (mass f) := by
  rw [mass_eq]
  exact moment_cont hf continuous_const

theorem pair_bound {f : ℝ → ℝ} {M : ℝ} (hf : ∀ x, |f x| ≤ M) (r x : ℝ) :
    pair f r x ≤ M^2 := by
  have hm := (abs_nonneg _).trans (hf x)
  rw [pair, sq]
  exact mul_le_mul (max_le ((le_abs_self _).trans (hf x)) hm)
    (max_le ((neg_le_abs _).trans (hf (x+r))) hm) (le_max_right _ _) hm

theorem mass_bound {f : ℝ → ℝ} {M : ℝ} (hf : ∀ x, |f x| ≤ M) (r : ℝ) :
    |mass f r| ≤ M^2 * (2*π) := by
  rw [mass, ← norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := M^2) ?_).trans_eq
    (by rw [sub_zero, abs_of_pos two_pi_pos])
  intro x _
  rw [norm_eq_abs, abs_of_nonneg (pair_nonneg f r x)]
  exact pair_bound hf r x

namespace Profile
variable {f : ℝ → ℝ} {B : ℝ} (h : Profile f B)
include h

theorem squared : Summable (fun a => slope f a ^ 2) := by
  have ht := h.coefficients one_test
  unfold coefficient at ht
  simpa only [one_mul] using ht

theorem logCoeff_bound : logCoeff f ≤ (B * (2*π))^2 / 6 := by
  refine div_le_div_of_nonneg_right ?_ (by norm_num)
  have hh := h.squared.tsum_le_tsum (fun a => by
    rw [sq]
    exact mul_le_mul_of_nonneg_right (h.slope_le a) (slope_bounds f a).1)
    (h.slopes.1.mul_left (B * (2*π)))
  rw [tsum_mul_left] at hh
  rw [sq]
  exact hh.trans (mul_le_mul_of_nonneg_left h.slopes.2 (mul_pos h.pos two_pi_pos).le)

theorem cubic : Cubic (mass f) (logCoeff f) (fluxCost 1 B) := by
  have hf := h.diff.continuous
  refine ⟨mass_cont hf, ?_, fourth_tail zero_lt_one (mass_cont hf)
    (mass_bound (supNorm_bound hf h.periodic))⟩
  intro r hr
  rw [mass_eq, logCoeff_eq]
  exact h.weighted_flux one_test hr.1 (hr.2.trans (by linarith [two_le_pi]))

theorem small_mass {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) : mass f r ≤ massCost B * r^3 := by
  have hb := h.pos
  have hc : 0 ≤ fluxCost 1 B := by unfold fluxCost; positivity
  have hh : r^4 ≤ r^3 := by
    rw [pow_succ]
    exact mul_le_of_le_one_right (pow_nonneg hr.1.le _) hr.2
  unfold massCost
  rw [add_mul]
  linarith only [(abs_le.mp (h.cubic.bound r hr)).2,
    mul_le_mul_of_nonneg_left hh hc, mul_le_mul_of_nonneg_right h.logCoeff_bound
      (pow_nonneg hr.1.le 3)]

end Profile
end DeGregorio.Flux

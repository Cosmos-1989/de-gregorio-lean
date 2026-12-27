module
public import DeGregorio.DampedCosine
public import DeGregorio.Forms
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# The symbol of the dissipation

The interchange uses the integrals of the nonnegative modes after
multiplication by the cosine difference. The bare kernel has a
nonintegrable singularity at zero.
-/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Spectral

def symbolRow (z h : ℝ) := Ray.k h * (1 - cos (z*h))

theorem row_nonneg (z h : ℝ) : 0 ≤ symbolRow z h :=
  mul_nonneg (Ray.k_nonneg _) (sub_nonneg.mpr (cos_le_one _))

theorem symbol_integrable (z : ℝ) : Integrable (symbolRow z) := by
  have hm : Measurable (symbolRow z) :=
    Ray.k_measurable.mul (measurable_const.sub (measurable_const.mul measurable_id).cos)
  refine (Ray.split_bound hm (row_nonneg z) (A := 2) (B := z^2 / 2 * cosh 1) ?_ ?_).1
  · intro h
    rw [symbolRow,mul_comm]
    exact mul_le_mul_of_nonneg_right (by linarith [neg_one_le_cos (z*h)]) (Ray.k_nonneg h)
  intro h hh
  have hl : 1 - cos (z*h) ≤ z^2/2 * h^2 := by
    linarith only [one_sub_sq_div_two_le_cos (x := z*h)]
  rw [symbolRow,mul_comm]
  refine (mul_le_mul_of_nonneg_right hl (Ray.k_nonneg _)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (Ray.k_order (abs_le.mpr hh)) (by positivity)

theorem symbol_eval (z : ℝ) :
    4 * (∫ h in Ioi (0:ℝ), symbolRow z h) = Symbol.mu z := by
  have ha (n : ℕ) : (∫ h in Ioi (0:ℝ), ‖component z n h‖) = z * resolvent z n := by
    simp only [norm_eq_abs,abs_of_nonneg (component_nonneg _ _ _),(mode_integral z n).2]
  have hs : Summable (fun n => ∫ h in Ioi (0:ℝ), ‖component z n h‖) := by
    simp only [ha]
    exact (summable_resolvent z).mul_left _
  have he : (∫ h in Ioi (0:ℝ), symbolRow z h) =
      ∑' n : ℕ, (∫ h in Ioi (0:ℝ), component z n h) := by
    rw [integral_tsum_of_summable_integral_norm (fun n => (mode_integral z n).1.integrable) hs]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with h hh
    exact (component_sum z hh).symm
  rw [he]
  simp_rw [(mode_integral z _).2]
  rw [tsum_mul_left,odd_lattice,Symbol.mu]
  ring

theorem mu_nonneg (z : ℝ) : 0 ≤ Symbol.mu z := by
  rw [← symbol_eval]
  exact mul_nonneg (by norm_num) (integral_nonneg (row_nonneg z))

end DeGregorio.Spectral

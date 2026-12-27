module
public import DeGregorio.Bracket

/-!
# Absolute bounds after the integration in space

At the singular end the bracket supplies a half power. At infinity
one only uses boundedness. These are bounds on the integral of the
absolute value and hence also control every subsequent change of order.
-/

@[expose] public section
noncomputable section
open Real Set MeasureTheory
namespace DeGregorio.Flux

def density (f Q : ℝ → ℝ) (x r : ℝ) := bracket Q x r * pair f r x / r^4
def major (f Q : ℝ → ℝ) (r : ℝ) := ∫ x, ‖density f Q x r‖ ∂periodMeasure
def nearCost (B P : ℝ) := 2 * P * massCost B
def farCost (M P : ℝ) := 2 * (P+P) * (M^2 * (2*π))

theorem density_cont {f Q : ℝ → ℝ} (hf : Continuous f) (hq : Continuous Q) (r : ℝ) :
    Continuous (fun x => density f Q x r) :=
  ((bracket_cont hq r).mul (pair_cont hf r)).div_const _

theorem density_meas {f Q : ℝ → ℝ} (hf : Continuous f) (hq : Continuous Q) :
    Measurable (Function.uncurry (density f Q)) := by
  have hp : Continuous (fun z : ℝ × ℝ => pair f z.2 z.1) := by
    unfold pair
    fun_prop
  exact ((bracket_meas hq).mul hp.measurable).div (measurable_snd.pow_const 4)

theorem major_nonneg (f Q : ℝ → ℝ) (r : ℝ) : 0 ≤ major f Q r :=
  integral_nonneg (fun _ => norm_nonneg _)

theorem major_meas {f Q : ℝ → ℝ} (hf : Continuous f) (hq : Continuous Q) :
    StronglyMeasurable (major f Q) :=
  (density_meas hf hq).norm.stronglyMeasurable.integral_prod_left'

theorem major_le {f Q : ℝ → ℝ} {P r : ℝ} (hf : Continuous f) (hq : Continuous Q)
    (hb : ∀ x, |bracket Q x r| ≤ P) :
    major f Q r ≤ P * mass f r / r^4 := by
  have he : major f Q r = moment f (fun x => |bracket Q x r|) r / r^4 := by
    simp only [major, norm_eq_abs, density, abs_div, abs_mul,
      abs_of_nonneg (pair_nonneg f r _), abs_of_nonneg (show 0 ≤ r^4 by positivity),
      moment, integral_div, periodMeasure, intervalIntegral.integral_of_le two_pi_pos.le]
  rw [he]
  refine div_le_div_of_nonneg_right ((le_abs_self _).trans ?_) (by positivity)
  exact moment_bound hf (bracket_cont hq r).abs (fun x => by simpa using hb x) r

theorem near_bound {f Q : ℝ → ℝ} {B P r : ℝ} (hf : Profile f B) (hq : Half Q P)
    (hr : r ∈ Ioc (0 : ℝ) 1) :
    major f Q r ≤ nearCost B P * r ^ (-(1/2) : ℝ) := by
  refine (major_le hf.diff.continuous hq.cont (fun x => hq.small x hr)).trans ?_
  have hp := hq.nonneg
  have hh := hr.1
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hf.small_mass hr)
    (show 0 ≤ 2*(P*√r) by positivity)) (by positivity : 0 ≤ r^4)).trans_eq ?_
  rw [Real.rpow_neg hh.le, ← Real.sqrt_eq_rpow, nearCost]
  have hs := Real.sq_sqrt hh.le
  field_simp
  rw [hs]
  ring

theorem far_bound {f Q : ℝ → ℝ} {M P r : ℝ} (hf : Continuous f) (hb : ∀ x, |f x| ≤ M)
    (hq : Half Q P) (hr : 0 < r) : major f Q r ≤ farCost M P * (r^4)⁻¹ := by
  refine (major_le hf hq.cont (fun x => hq.large x hr)).trans ?_
  rw [farCost, ← div_eq_mul_inv]
  have hp := hq.nonneg
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    ((le_abs_self _).trans (mass_bound hb r)) (by positivity)) (by positivity)

end DeGregorio.Flux

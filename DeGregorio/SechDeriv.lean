module
public import DeGregorio.SechTransform

/-!
# The cubic secant from two derivatives

The derivative estimates are on the whole line. They justify
multiplication by the frequency twice in the Fourier integral.
-/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter
namespace DeGregorio.Spectral

def slope (t : ℝ) := -sinh (t/2) / (2*cosh (t/2)^2)
def accel (t : ℝ) := sech t / 4 - sech t ^ 3 / 2

theorem sech_deriv (t : ℝ) : HasDerivAt sech (slope t) t := by
  have h := cosh_pos (t/2)
  have he := (hasDerivAt_cosh (t/2)).comp t ((hasDerivAt_id' t).div_const 2)
  convert (hasDerivAt_const t (1:ℝ)).fun_div he h.ne' using 1
  · rfl
  simp only [slope,Function.comp_apply]
  ring

theorem slope_deriv (t : ℝ) : HasDerivAt slope (accel t) t := by
  have h := cosh_pos (t/2)
  have hd := (hasDerivAt_id' t).div_const 2
  have hs := (hasDerivAt_sinh (t/2)).comp t hd
  have hc := (hasDerivAt_cosh (t/2)).comp t hd
  convert hs.neg.fun_div ((hc.fun_pow 2).const_mul 2) (by
    simp only [Function.comp_apply]; positivity) using 1
  · rfl
  simp only [accel,sech,Function.comp_apply]
  field_simp
  norm_num [Pi.neg_apply]
  linear_combination 8 * cosh (t/2) * cosh_sq_sub_sinh_sq (t/2)

theorem slope_bound (t : ℝ) : |slope t| ≤ sech t := by
  have h := cosh_pos (t/2)
  have hb : |sinh (t/2)| ≤ cosh (t/2) := by
    apply abs_le.mpr
    constructor
    · linarith [cosh_add_sinh (t/2),exp_pos (t/2)]
    · linarith [cosh_sub_sinh (t/2),exp_pos (-(t/2))]
  rw [slope,abs_div,abs_neg,abs_of_pos (by positivity : 0 < 2*cosh (t/2)^2),sech]
  field_simp
  linarith

theorem slope_int : Integrable slope := by
  have hc : Continuous slope := continuous_iff_continuousAt.mpr
    (fun t => (slope_deriv t).continuousAt)
  exact sech_int.mono' hc.aestronglyMeasurable
    (Eventually.of_forall fun t => by rw [norm_eq_abs]; exact slope_bound t)

theorem cube_int : Integrable (fun t => sech t ^ 3) := by
  refine sech_int.mono' (sech_cont.pow _).aestronglyMeasurable (Eventually.of_forall fun t => ?_)
  have hp := sech_pos t
  rw [norm_eq_abs,abs_of_pos (by positivity : 0 < sech t^3)]
  exact pow_le_of_le_one hp.le (sech_le t) (by decide)

theorem accel_int : Integrable accel :=
  (sech_int.div_const 4).sub (cube_int.div_const 2)

theorem accel_ft (ξ : ℝ) :
    ft accel ξ = -(angular ξ : ℂ)^2 * ft sech ξ := by
  rw [ft_deriv slope_int accel_int slope_deriv,
    ft_deriv sech_int slope_int sech_deriv]
  linear_combination ((angular ξ:ℂ)^2 * ft sech ξ) * Complex.I_sq

end DeGregorio.Spectral

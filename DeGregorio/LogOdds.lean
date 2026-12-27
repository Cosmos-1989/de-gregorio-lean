module
public import DeGregorio.OddLattice
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# The beta integral on the logarithmic line

The logistic substitution maps the entire line onto the open unit
interval. Working on open sets keeps both complex powers away from zero.
-/

@[expose] public section
noncomputable section
open Real MeasureTheory Set
namespace DeGregorio.Spectral

def logistic (t : ℝ) := exp t / (1+exp t)

theorem complement (t : ℝ) : 1 - logistic t = 1 / (1+exp t) := by
  unfold logistic
  field_simp
  ring

theorem logistic_pos (t : ℝ) : 0 < logistic t := by unfold logistic; positivity

theorem complement_pos (t : ℝ) : 0 < 1 - logistic t := by rw [complement]; positivity

theorem logistic_deriv (t : ℝ) :
    HasDerivAt logistic (logistic t * (1-logistic t)) t := by
  have he := hasDerivAt_exp t
  convert he.fun_div ((hasDerivAt_const t (1:ℝ)).fun_add he) (by dsimp; positivity) using 1
  · rfl
  rw [complement,logistic]
  field_simp
  ring

theorem logistic_log (t : ℝ) : log (logistic t) = t - log (1+exp t) := by
  rw [logistic,log_div (by positivity) (by positivity),log_exp]

theorem complement_log (t : ℝ) : log (1 - logistic t) = -log (1+exp t) := by
  rw [complement,one_div,log_inv]

theorem logistic_inj : Function.Injective logistic := by
  intro x y he
  have h : ∀ t, log (logistic t) - log (1-logistic t) = t := by
    intro t
    rw [logistic_log,complement_log]
    ring
  exact (h x).symm.trans (by rw [he,h])

theorem logistic_image : logistic '' univ = Ioo 0 1 := by
  ext x
  constructor
  · rintro ⟨t, -, rfl⟩
    exact ⟨logistic_pos t,sub_pos.mp (complement_pos t)⟩
  rintro ⟨hx,hu⟩
  have hp : 0 < 1 - x := sub_pos.mpr hu
  refine ⟨log (x/(1-x)),mem_univ _,?_⟩
  rw [logistic,exp_log (by positivity)]
  field_simp
  ring

def betaRow (z : ℂ) (x : ℝ) := (x:ℂ)^(z-1) * (1-(x:ℂ))^(1-z-1)

theorem beta_line (z : ℂ) :
    Complex.betaIntegral z (1-z) =
      ∫ t, (logistic t * (1-logistic t)) • betaRow z (logistic t) := by
  rw [Complex.betaIntegral,intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1),
    integral_Ioc_eq_integral_Ioo,← logistic_image]
  have he := integral_image_eq_integral_abs_deriv_smul (f := logistic)
    (f' := fun t => logistic t * (1-logistic t)) .univ
    (fun t _ => (logistic_deriv t).hasDerivWithinAt) logistic_inj.injOn (betaRow z)
  simpa only [abs_of_pos (mul_pos (logistic_pos _) (complement_pos _)),setIntegral_univ,betaRow] using! he

theorem beta_value (z : ℝ) :
    Complex.betaIntegral (point z) (1-point z) = (π:ℂ) / (cosh (π*z):ℂ) := by
  rw [Complex.betaIntegral_eq_Gamma_mul_div _ _ (by norm_num [point]) (by norm_num [point]),
    add_sub_cancel,Complex.Gamma_one,div_one,Complex.Gamma_mul_Gamma_one_sub,point_sin]

end DeGregorio.Spectral

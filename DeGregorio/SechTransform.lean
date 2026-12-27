module
public import DeGregorio.LogOdds
public import DeGregorio.RealSpectrum

/-!
# Fourier transform of the hyperbolic secant at half scale
-/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter
namespace DeGregorio.Spectral

def sech (t : ℝ) := 1 / cosh (t/2)

theorem sech_cont : Continuous sech := by
  unfold sech
  exact continuous_const.div (by fun_prop) (fun x => (cosh_pos _).ne')

theorem sech_pos (t : ℝ) : 0 < sech t := one_div_pos.mpr (cosh_pos _)

theorem sech_le (t : ℝ) : sech t ≤ 1 := by
  rw [sech,div_le_iff₀ (cosh_pos _),one_mul]
  exact one_le_cosh _

theorem sech_exp (t : ℝ) : sech t = 2 * exp (t/2) / (1+exp t) := by
  have h := exp_pos (t/2)
  rw [sech,cosh_eq,exp_neg,show exp t = exp (t/2) * exp (t/2) by rw [← exp_add,add_halves]]
  field_simp
  ring

theorem sech_int : Integrable sech := by
  apply Ray.exp_bound_integrable sech_cont (c := 0) (C := 2)
    (by norm_num : (0:ℝ) < 1/2) (by norm_num : -(1/2:ℝ) < 0)
  · intro t _
    rw [abs_of_pos (sech_pos _),sech_exp,show (1/2:ℝ)*t=t/2 by ring]
    exact div_le_self (by positivity) (by linarith [exp_pos t])
  intro t _
  rw [abs_of_pos (sech_pos _),sech_exp,div_le_iff₀ (by positivity),mul_add,mul_one,
    mul_assoc,← exp_add,show -(1/2:ℝ)*t+t=t/2 by ring]
  exact le_add_of_nonneg_left (by positivity)

private theorem combine (x : ℝ) (hx : 0 < x) (z : ℂ) :
    (x:ℂ) * (x:ℂ)^(z-1) = Complex.exp ((log x : ℂ) * z) := by
  have hn : (x:ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have he := Complex.cpow_add (1:ℂ) (z-1) hn
  rw [Complex.cpow_one,show (1:ℂ)+(z-1) = z by ring] at he
  rw [← he,Complex.cpow_def_of_ne_zero hn,Complex.ofReal_log hx.le]

theorem beta_phase (ξ t : ℝ) :
    (logistic t * (1-logistic t)) • betaRow (point (-angular ξ)) (logistic t) =
      (2:ℂ)⁻¹ * (phase (-ξ) t * (sech t:ℂ)) := by
  rw [Complex.real_smul,betaRow,Complex.ofReal_mul,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.ofReal_one,
    mul_mul_mul_comm,combine _ (logistic_pos _),combine _ (complement_pos _),← Complex.exp_add,
    logistic_log,complement_log,phase,sech_exp,point,angular,angular]
  simp only [Complex.ofReal_sub,Complex.ofReal_neg,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_ofNat]
  rw [show (↑t - ↑(log (1+exp t))) * (1/2 + -(2*(π:ℂ)*↑ξ) * Complex.I) +
      -↑(log (1+exp t)) * (1 - (1/2 + -(2*(π:ℂ)*↑ξ) * Complex.I)) =
        (2*(π:ℂ)* -↑ξ*↑t) * Complex.I + ↑t/2 + -↑(log (1+exp t)) by ring,
    Complex.exp_add,Complex.exp_add,Complex.exp_neg,Complex.ofReal_log (by positivity),
    Complex.exp_log (by exact_mod_cast (by positivity : (1+exp t) ≠ 0))]
  push_cast
  ring

theorem sech_ft (ξ : ℝ) :
    ft sech ξ = ((2*π / cosh (π*angular ξ):ℝ) : ℂ) := by
  have he := beta_value (-angular ξ)
  rw [beta_line,mul_neg,cosh_neg] at he
  simp only [beta_phase,integral_const_mul] at he
  rw [ft_apply]
  simp only [Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_ofNat]
  linear_combination (2:ℂ) * he

end DeGregorio.Spectral

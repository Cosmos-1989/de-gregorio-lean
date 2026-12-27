module
public import DeGregorio.KernelSeries

/-! # An explicit primitive for each positive Laplace mode -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Spectral

def damped (z : ℝ) (n : ℕ) (h : ℝ) :=
  exp (-rate n * h) * (rate n * (rate n * cos (z*h) - z * sin (z*h)) /
    (rate n ^ 2 + z^2) - 1)

theorem damped_deriv (z : ℝ) (n : ℕ) (h : ℝ) :
    HasDerivAt (damped z n) (component z n h) h := by
  have hp := rate_pos n
  have hh := hasDerivAt_id' h
  have hi := hh.const_mul z
  have hj := (((hi.cos.const_mul (rate n)).fun_sub (hi.sin.const_mul z)).const_mul
    (rate n)).div_const (rate n^2+z^2)
  refine (((hh.const_mul (-rate n)).exp).fun_mul (hj.sub_const 1)).congr_deriv ?_
  unfold component
  field_simp
  ring

theorem damped_limit (z : ℝ) (n : ℕ) : Tendsto (damped z n) atTop (𝓝 0) := by
  have hp := rate_pos n
  have he := Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg
    (neg_lt_zero.mpr hp))
  let B := rate n * (rate n + |z|) / (rate n^2+z^2) + 1
  refine squeeze_zero_norm (a := fun h => exp (-rate n*h)*B) (fun h => ?_) ?_
  · rw [norm_eq_abs,damped,abs_mul,abs_of_pos (exp_pos _)]
    refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ?_) (exp_pos _).le
    rw [abs_one,abs_div,abs_mul,abs_of_pos hp,abs_of_pos (by positivity : 0 < rate n^2+z^2)]
    refine add_le_add_left (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ?_) hp.le) (by positivity)) _
    rw [abs_mul,abs_mul,abs_of_pos hp]
    exact add_le_add (mul_le_of_le_one_right hp.le (abs_cos_le_one _))
      (mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _))
  simpa only [Function.comp_def,id_eq,zero_mul] using he.mul_const B

theorem mode_integral (z : ℝ) (n : ℕ) :
    IntegrableOn (component z n) (Ioi 0) ∧
    (∫ h in Ioi (0:ℝ), component z n h) = z * resolvent z n := by
  have ht := damped_limit z n
  have hd := damped_deriv z n
  have hi : IntegrableOn (component z n) (Ioi 0) :=
    integrableOn_Ioi_deriv_of_nonneg' (fun h _ => hd h)
      (fun h _ => component_nonneg z n h) ht
  refine ⟨hi,?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_tendsto (hd 0).continuousAt.continuousWithinAt
    (fun h _ => hd h) hi ht,damped,resolvent]
  simp only [mul_zero,cos_zero,sin_zero,exp_zero,mul_one,sub_zero,one_mul]
  have hp := rate_pos n
  field_simp
  ring

end DeGregorio.Spectral

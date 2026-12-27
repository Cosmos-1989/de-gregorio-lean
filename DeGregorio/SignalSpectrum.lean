module
public import DeGregorio.RealSpectrum
public import DeGregorio.SineLimit

/-!
# An integrable spectral majorant for a logarithmic profile

Both the profile and its first derivative are integrable. A Cauchy
majorant for the squared transform follows directly, so inversion
can be applied to the autocorrelation.
-/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Spectral
open Ray

def power (f : ℝ → ℝ) (ξ : ℝ) := ‖ft f ξ‖ ^ 2

theorem power_cont {f : ℝ → ℝ} (hf : Integrable f) : Continuous (power f) :=
  (ft_cont hf).norm.pow 2

theorem power_nonneg (f : ℝ → ℝ) (ξ : ℝ) : 0 ≤ power f ξ := sq_nonneg _

variable {F G : ℝ → ℝ} (s : Signal F G)
include s

theorem ft_slope (ξ : ℝ) :
    ft G ξ = (angular ξ : ℂ) * Complex.I * ft F ξ :=
  ft_deriv s.profile.integrable s.derivative.integrable s.equation ξ

theorem norm_slope (ξ : ℝ) :
    ‖ft G ξ‖ = |angular ξ| * ‖ft F ξ‖ := by
  rw [ft_slope s,norm_mul,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,norm_eq_abs]

theorem power_slope (ξ : ℝ) : power G ξ = angular ξ ^ 2 * power F ξ := by
  rw [power,norm_slope s,mul_pow,sq_abs,power]

theorem power_bound (ξ : ℝ) :
    power F ξ ≤ ((∫ t, |F t|)^2 + (∫ t, |G t|)^2) * (1 / (1+ξ^2)) := by
  have hp : 1 ≤ 2*π := by linarith [two_le_pi]
  have hi : |ξ| * ‖ft F ξ‖ ≤ ∫ t, |G t| := by
    refine le_trans ?_ (ft_bound G ξ)
    rw [norm_slope s,angular,abs_mul,abs_of_pos (by positivity : (0:ℝ)<2*π)]
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (abs_nonneg _) hp) (norm_nonneg _)
  have he := pow_le_pow_left₀ (by positivity) hi 2
  rw [mul_pow,sq_abs] at he
  have hj := pow_le_pow_left₀ (norm_nonneg _) (ft_bound F ξ) 2
  rw [power,mul_one_div,le_div_iff₀ (by positivity)]
  linarith only [he,hj]

theorem power_int : Integrable (power F) := by
  have hi := (even_integral (H := fun ξ => 1 / (1+ξ^2))
    (fun ξ => by rw [neg_sq]) Line.cauchy_mass.1).1
  refine (hi.const_mul ((∫ t, |F t|)^2 + (∫ t, |G t|)^2)).mono'
    (power_cont s.profile.integrable).aestronglyMeasurable (Eventually.of_forall fun ξ => ?_)
  rw [norm_eq_abs,abs_of_nonneg (power_nonneg _ _)]
  exact power_bound s ξ

end DeGregorio.Spectral

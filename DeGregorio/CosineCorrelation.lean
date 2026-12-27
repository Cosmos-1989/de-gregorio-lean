module
public import DeGregorio.TransformCorr
public import DeGregorio.SignalSpectrum

/-! # Inversion at every displacement for the autocorrelation -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Spectral
open Ray

theorem inverse_int {f : ℝ → ℂ} (hf : Integrable f) (x : ℝ) :
    Integrable (fun ξ => phase ξ x * f ξ) := by
  have hc : Continuous (fun ξ => phase ξ x) :=
    phase_cont.comp (continuous_id.prodMk continuous_const)
  exact hf.bdd_mul (c := 1) hc.aestronglyMeasurable
    (Eventually.of_forall fun _ => (phase_norm _ _).le)

theorem cosine_int {P : ℝ → ℝ} (hp : Integrable P) (h : ℝ) :
    Integrable (fun ξ => P ξ * cos (angular ξ * h)) := by
  have hc : Continuous (fun ξ => cos (angular ξ * h)) := by unfold angular; fun_prop
  exact hp.mul_bdd (c := 1) hc.aestronglyMeasurable
    (Eventually.of_forall fun ξ => by rw [norm_eq_abs]; exact abs_cos_le_one _)

theorem real_inverse {c P : ℝ → ℝ} (hc : Continuous c) (hi : Integrable c) (hp : Integrable P)
    (he : ∀ ξ, ft c ξ = (P ξ : ℂ)) (h : ℝ) :
    c h = ∫ ξ, P ξ * cos (angular ξ * h) := by
  have hI : Integrable (ft c) := by
    rw [show ft c = fun ξ => (P ξ : ℂ) from funext he]
    exact hp.ofReal
  have hg : ∫ ξ, (phase ξ h * ft c ξ).re = c h := by
    have hu := integral_re (inverse_int hI h)
    rw [← invert hc hi hI] at hu
    exact hu
  refine hg.symm.trans (integral_congr_ae (Eventually.of_forall fun ξ => ?_))
  dsimp only
  rw [he,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,phase_real,mul_zero,
    sub_zero,mul_comm]

variable {F G : ℝ → ℝ} (s : Signal F G)
include s

theorem auto_inverse (h : ℝ) :
    corr F F h = ∫ ξ, power F ξ * cos (angular ξ * h) :=
  real_inverse (s.profile.corr_cont s.profile)
    (corr_int s.profile.integrable s.profile.integrable) (power_int s)
    (ft_auto s.profile.integrable) h

theorem parseval : (∫ x, F x ^ 2) = ∫ ξ, power F ξ := by
  simpa only [corr_self_zero,mul_zero,cos_zero,mul_one] using auto_inverse s 0

theorem loss_formula (h : ℝ) :
    loss F h = ∫ ξ, power F ξ * (1 - cos (angular ξ * h)) := by
  simp only [loss,corr_self_zero,parseval s,auto_inverse s h,mul_sub,mul_one]
  rw [integral_sub (power_int s) (cosine_int (power_int s) h)]

end DeGregorio.Spectral

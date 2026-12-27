module
public import Mathlib.Analysis.Fourier.FourierTransformDeriv
public import Mathlib.Analysis.Fourier.Inversion
public import DeGregorio.RayIdentity

/-!
# Fourier conventions on the logarithmic line

The integration variable ξ is the frequency in cycles. All symbols
in the paper take angular frequency 2πξ. Keeping this conversion
explicit lets us use Lebesgue measure in the inversion formula.
-/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped FourierTransform ComplexConjugate
namespace DeGregorio.Spectral

def angular (ξ : ℝ) := 2*π*ξ

def phase (ξ t : ℝ) := Complex.exp (((angular ξ * t : ℝ) : ℂ) * Complex.I)

def ft (f : ℝ → ℝ) : ℝ → ℂ := 𝓕 (fun t => (f t : ℂ))

theorem phase_cont : Continuous (Function.uncurry phase) := by
  unfold Function.uncurry phase angular
  fun_prop

theorem phase_norm (ξ t : ℝ) : ‖phase ξ t‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem phase_real (ξ t : ℝ) : (phase ξ t).re = cos (angular ξ * t) :=
  Complex.exp_ofReal_mul_I_re _

theorem phase_zero (ξ : ℝ) : phase ξ 0 = 1 := by simp [phase]

theorem phase_neg (ξ t : ℝ) : conj (phase ξ t) = phase (-ξ) t := by
  rw [phase,phase,← Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I,angular,angular]
  push_cast
  congr 1
  ring

theorem phase_cancel (ξ t h : ℝ) :
    phase ξ t * phase (-ξ) (t+h) = phase (-ξ) h := by
  rw [phase,phase,phase,← Complex.exp_add]
  unfold angular
  push_cast
  congr 1
  ring

theorem ft_apply (f : ℝ → ℝ) (ξ : ℝ) :
    ft f ξ = ∫ t, phase (-ξ) t * (f t : ℂ) := by
  rw [ft,Real.fourier_real_eq_integral_exp_smul]
  simp only [phase,smul_eq_mul,angular,show ∀ t : ℝ, -2*π*t*ξ = 2*π*(-ξ)*t from
    fun _ => by ring]

theorem conjugate_ft (f : ℝ → ℝ) (ξ : ℝ) :
    conj (ft f ξ) = ∫ t, phase ξ t * (f t : ℂ) := by
  rw [ft_apply,← integral_conj]
  simp only [map_mul,phase_neg,neg_neg,Complex.conj_ofReal]

theorem ft_bound (f : ℝ → ℝ) (ξ : ℝ) : ‖ft f ξ‖ ≤ ∫ t, |f t| := by
  simpa only [Complex.norm_real,norm_eq_abs] using!
    Real.norm_fourier_le_integral_norm (fun t => (f t : ℂ)) ξ

theorem phase_mul_int {f : ℝ → ℂ} (hf : Integrable f) (ξ : ℝ) :
    Integrable (fun t => phase ξ t * f t) :=
  hf.bdd_mul (c := 1) (phase_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    (Eventually.of_forall fun _ => (phase_norm _ _).le)

theorem ft_cont {f : ℝ → ℝ} (hf : Integrable f) : Continuous (ft f) := by
  apply continuous_iff_continuousAt.mpr
  intro ξ
  simp only [ContinuousAt,show ft f = fun z => ∫ t, phase (-z) t * (f t : ℂ)
    from funext (ft_apply f)]
  refine tendsto_integral_filter_of_dominated_convergence (fun t => |f t|)
    (Eventually.of_forall fun z => (phase_mul_int hf.ofReal (-z)).aestronglyMeasurable)
    (Eventually.of_forall fun z => Eventually.of_forall fun t => ?_) hf.abs
    (Eventually.of_forall fun t => ?_)
  · rw [norm_mul,phase_norm,one_mul,Complex.norm_real,norm_eq_abs]
  exact ((phase_cont.comp (continuous_neg.prodMk continuous_const)).mul continuous_const).tendsto ξ

theorem invert {f : ℝ → ℝ} (hf : Continuous f) (hi : Integrable f)
    (ht : Integrable (ft f)) (x : ℝ) :
    (f x : ℂ) = ∫ ξ, phase ξ x * ft f ξ := by
  have hi' : Integrable (fun t => (f t : ℂ)) := hi.ofReal
  have he := hi'.fourierInv_fourier_eq (v := x) ht hf.ofReal.continuousAt
  rw [Real.fourierInv_eq_fourier_neg,Real.fourier_real_eq_integral_exp_smul] at he
  refine he.symm.trans ?_
  simp only [phase,smul_eq_mul,angular,ft,show ∀ ξ : ℝ, -2*π*ξ*(-x) = 2*π*ξ*x from
    fun _ => by ring]

theorem ft_deriv {F G : ℝ → ℝ} (hf : Integrable F) (hg : Integrable G)
    (hd : ∀ t, HasDerivAt F (G t) t) (ξ : ℝ) :
    ft G ξ = (angular ξ : ℂ) * Complex.I * ft F ξ := by
  have he : deriv (fun t => (F t : ℂ)) = fun t => (G t : ℂ) :=
    funext fun t => (hd t).ofReal_comp.deriv
  have hu := Real.fourier_deriv (f := fun t => (F t : ℂ)) hf.ofReal
    (fun t => (hd t).ofReal_comp.differentiableAt) (by rw [he]; exact hg.ofReal)
  rw [he] at hu
  simp only [ft,hu,smul_eq_mul,angular]
  push_cast
  ring

end DeGregorio.Spectral

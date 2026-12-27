module
public import DeGregorio.RealSpectrum

/-!
# Fourier transform of a correlation

The shear (t,h) ↦ (t,t+h) preserves Lebesgue measure. It proves
absolute integrability first and then splits the exponential into
the two frequency factors with opposite signs.
-/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped FourierTransform ComplexConjugate
namespace DeGregorio.Spectral
open Ray

def shear (p : ℝ × ℝ) := (p.1,p.1+p.2)

theorem shear_preserves : MeasurePreserving shear plane plane :=
  measurePreserving_prod_add (volume : Measure ℝ) (volume : Measure ℝ)

theorem shear_embedding : MeasurableEmbedding shear :=
  (MeasurableEquiv.shearAddRight ℝ).measurableEmbedding

variable {f g : ℝ → ℝ}

theorem shear_int (hf : Integrable f) (hg : Integrable g) :
    Integrable (fun p : ℝ × ℝ => f p.1 * g (p.1+p.2)) plane :=
  (shear_preserves.integrable_comp_emb shear_embedding).mpr (hf.mul_prod hg)

theorem corr_int (hf : Integrable f) (hg : Integrable g) : Integrable (corr f g) :=
  (shear_int hf hg).integral_prod_right

theorem ft_corr (hf : Integrable f) (hg : Integrable g) (ξ : ℝ) :
    ft (corr f g) ξ = conj (ft f ξ) * ft g ξ := by
  let A (p : ℝ × ℝ) := phase (-ξ) p.2 * (↑(f p.1 * g (p.1+p.2)) : ℂ)
  have hs : Integrable (fun p : ℝ × ℝ => (↑(f p.1 * g (p.1+p.2)) : ℂ)) plane :=
    (shear_int hf hg).ofReal
  have hm : Continuous (fun p : ℝ × ℝ => phase (-ξ) p.2) :=
    phase_cont.comp (continuous_const.prodMk continuous_snd)
  have hi : Integrable A plane := hs.bdd_mul (c := 1) hm.aestronglyMeasurable
    (Eventually.of_forall fun _ => (phase_norm _ _).le)
  have hl : ft (corr f g) ξ = ∫ p, A p ∂plane := by
    rw [ft_apply,integral_prod_symm _ hi]
    simp only [A,corr,integral_const_mul,integral_complex_ofReal]
  let B := fun t => phase ξ t * (f t : ℂ)
  let C := fun t => phase (-ξ) t * (g t : ℂ)
  have he : A = (fun p : ℝ × ℝ => B p.1 * C p.2) ∘ shear := by
    funext p
    simp only [A,B,C,Function.comp_apply,shear,Complex.ofReal_mul]
    rw [← phase_cancel ξ p.1 p.2]
    ring
  rw [hl,he,conjugate_ft,ft_apply]
  exact (shear_preserves.integral_comp shear_embedding
    (fun p : ℝ × ℝ => B p.1 * C p.2)).trans (integral_prod_mul B C)

theorem ft_auto (hf : Integrable f) (ξ : ℝ) :
    ft (corr f f) ξ = ((‖ft f ξ‖ ^ 2 : ℝ) : ℂ) := by
  rw [ft_corr hf hf,Complex.conj_mul',Complex.ofReal_pow]

end DeGregorio.Spectral

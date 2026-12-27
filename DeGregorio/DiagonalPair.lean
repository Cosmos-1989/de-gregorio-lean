module
public import DeGregorio.DiagonalTransform
public import DeGregorio.EnergyFourier

/-!
# The mixed spectrum on the diagonal

Invert only the translation-invariant kernel. This avoids any need
for the transforms of the signed derivatives to be integrable.
-/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter
open scoped ComplexConjugate
namespace DeGregorio.Spectral
open Mixed Ray
variable {f g : ℝ → ℝ}

theorem ft_real (hf : Integrable f) (ξ : ℝ) :
    (ft f ξ).re = ∫ h, f h * cos (angular ξ*h) := by
  have hi : Integrable (fun h => phase (-ξ) h * (f h:ℂ)) := phase_mul_int hf.ofReal _
  have he : (ft f ξ).re = ∫ h, (phase (-ξ) h * (f h:ℂ)).re := by
    rw [ft_apply]
    exact (integral_re hi).symm
  rw [he]
  refine integral_congr_ae (Eventually.of_forall fun h => ?_)
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
    phase_real,angular,mul_neg,neg_mul,cos_neg,mul_comm]

theorem ker_duality (hf : Integrable f) (c : ℝ) :
    Integrable (fun ξ => weight c ξ * (ft f ξ).re) ∧
    (∫ h, f h * ker c h) = ∫ ξ, weight c ξ * (ft f ξ).re := by
  let A (h ξ : ℝ) := f h * weight c ξ * cos (angular ξ*h)
  have hm : Continuous (fun p : ℝ × ℝ => cos (angular p.2*p.1)) := by unfold angular; fun_prop
  have hi : Integrable (Function.uncurry A) Ray.plane :=
    (hf.mul_prod (weight_int c)).mul_bdd (c := 1) hm.aestronglyMeasurable
      (Eventually.of_forall fun p => by rw [norm_eq_abs]; exact abs_cos_le_one _)
  have hl (h : ℝ) : ∫ ξ, A h ξ = f h * ker c h := by
    rw [real_inverse (ker_cont c) (ker_int c) (weight_int c) (ker_ft c),← integral_const_mul]
    simp only [A,mul_assoc]
  have hr (ξ : ℝ) : ∫ h, A h ξ = weight c ξ * (ft f ξ).re := by
    rw [ft_real hf,← integral_const_mul]
    simp only [A,mul_left_comm,mul_assoc]
  have hj := hi.integral_prod_right
  have he := integral_integral_swap hi
  simp only [Function.uncurry_apply_pair,hl,hr] at hj he
  exact ⟨hj,he⟩

theorem comparison_corr (hf : Integrable f) (hg : Integrable g) (c : ℝ) :
    pairing f g (comparison c 0) = ∫ h, corr f g h * ker c h := by
  have hi := (comparison_control c le_rfl).integral hf hg
  have hj := (shear_preserves.integrable_comp_emb shear_embedding).mpr hi
  refine (shear_preserves.integral_comp shear_embedding _).symm.trans ((integral_prod_symm _ hj).trans ?_)
  simp only [Function.comp_apply,shear,tensor,comparison_ker,add_sub_cancel_left,
    integral_mul_const,corr]

def cross (f g : ℝ → ℝ) (ξ : ℝ) := (conj (ft f ξ) * ft g ξ).re

theorem diagonal_formula (hf : Integrable f) (hg : Integrable g) (c : ℝ) :
    Integrable (fun ξ => weight c ξ * cross f g ξ) ∧
    pairing f g (comparison c 0) = ∫ ξ, weight c ξ * cross f g ξ := by
  rw [comparison_corr hf hg]
  simpa only [cross,ft_corr hf hg] using ker_duality (corr_int hf hg) c

theorem cross_bound (f g : ℝ → ℝ) (ξ : ℝ) :
    2 * |cross f g ξ| ≤ power f ξ + power g ξ := by
  have h := Complex.abs_re_le_norm (conj (ft f ξ) * ft g ξ)
  rw [norm_mul,Complex.norm_conj] at h
  unfold cross power
  linarith only [h,sq_nonneg (‖ft f ξ‖ - ‖ft g ξ‖)]

end DeGregorio.Spectral

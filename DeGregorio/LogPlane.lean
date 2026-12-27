module
public import DeGregorio.CorrectedKernel

/-!
# Change of variables on the positive quadrant

Apply the exponential substitution first to the absolute integral
and only then to the signed one. No integrability in physical
coordinates is assumed.
-/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter
open scoped ENNReal
namespace DeGregorio.Ray

abbrev ray := (volume : Measure ℝ).restrict (Ioi 0)
abbrev quadrant := ray.prod ray
def pull (W : ℝ × ℝ → ℝ) (z : ℝ × ℝ) :=
  exp z.1 * (exp z.2 * W (exp z.1,exp z.2))

theorem lintegral_exp (f : ℝ → ℝ≥0∞) :
    (∫⁻ x, ENNReal.ofReal (exp x) * f (exp x)) = ∫⁻ x, f x ∂ray := by
  unfold ray
  rw [← range_exp, ← image_univ]
  symm
  simpa using lintegral_image_eq_lintegral_abs_deriv_mul .univ
    (fun x _ => (hasDerivAt_exp x).hasDerivWithinAt) exp_injective.injOn f

theorem pull_meas {W : ℝ × ℝ → ℝ} (hw : Measurable W) : Measurable (pull W) := by
  have ht : Measurable (fun z : ℝ × ℝ => exp z.1) := measurable_exp.comp measurable_fst
  have hv : Measurable (fun z : ℝ × ℝ => exp z.2) := measurable_exp.comp measurable_snd
  exact ht.mul (hv.mul (hw.comp (ht.prodMk hv)))

theorem pull_abs {W : ℝ × ℝ → ℝ} (hw : Measurable W) :
    (∫⁻ z, ENNReal.ofReal |pull W z| ∂plane) =
      ∫⁻ z, ENNReal.ofReal |W z| ∂quadrant := by
  have h₁ : Measurable (fun z => ENNReal.ofReal |pull W z|) := (pull_meas hw).norm.ennreal_ofReal
  have h₂ : Measurable (fun z => ENNReal.ofReal |W z|) := hw.norm.ennreal_ofReal
  rw [lintegral_prod _ h₁.aemeasurable,lintegral_prod _ h₂.aemeasurable]
  refine Eq.trans ?_ (lintegral_exp (fun x => ∫⁻ y, ENNReal.ofReal |W (x,y)| ∂ray))
  refine lintegral_congr fun t => ?_
  simp only [pull,abs_mul,abs_of_pos (exp_pos _),ENNReal.ofReal_mul (exp_pos _).le]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_exp
    (fun y => ENNReal.ofReal |W (exp t,y)|)]

theorem pull_iff {W : ℝ × ℝ → ℝ} (hw : Measurable W) :
    Integrable (pull W) plane ↔ Integrable W quadrant := by
  have aux {f : ℝ × ℝ → ℝ} (hf : Measurable f) (μ : Measure (ℝ × ℝ)) :
      Integrable f μ ↔ (∫⁻ z, ENNReal.ofReal |f z| ∂μ) ≠ ⊤ := by
    have he := lintegral_ofReal_ne_top_iff_integrable (μ := μ) hf.norm.aestronglyMeasurable
      (Eventually.of_forall fun z => norm_nonneg (f z))
    rw [← integrable_norm_iff hf.aestronglyMeasurable]
    exact he.symm
  rw [aux (pull_meas hw),aux hw,pull_abs hw]

theorem pull_integral {W : ℝ × ℝ → ℝ} (hw : Measurable W) (hi : Integrable (pull W) plane) :
    (∫ z, pull W z ∂plane) = ∫ z, W z ∂quadrant := by
  rw [integral_prod _ hi,integral_prod _ ((pull_iff hw).mp hi)]
  refine Eq.trans ?_ (integral_comp_exp (fun x => ∫ y, W (x,y) ∂ray))
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only [pull,integral_const_mul,smul_eq_mul]
  have he := integral_comp_exp (fun y => W (exp t,y))
  simp only [smul_eq_mul] at he
  rw [he]

end DeGregorio.Ray

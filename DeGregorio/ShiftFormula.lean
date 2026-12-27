module
public import DeGregorio.TranslationEnergy

/-!
# Integrating first in the displacement between two log radii
-/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter
open scoped ENNReal
namespace DeGregorio.Ray

def byShift (F : ℝ → ℝ) (h : ℝ) := shiftEnergy F h * k h

theorem byShift_meas {F : ℝ → ℝ} (hf : Measurable F) : Measurable (byShift F) :=
  (shift_meas hf).measurable.mul k_measurable

theorem byShift_nonneg (F : ℝ → ℝ) (h : ℝ) : 0 ≤ byShift F h :=
  mul_nonneg (shift_nonneg F h) (k_nonneg _)

theorem shear_density (F : ℝ → ℝ) (t h : ℝ) :
    energyDensity F (t,t+h) = (F t - F (t+h))^2 * k h := by
  simp only [energyDensity,sub_add_cancel_left,kernel_even]

theorem shift_formula {F : ℝ → ℝ} (hf : Measurable F) (hi : Integrable (fun x => F x^2))
    (hh : Integrable (byShift F)) : D F ≠ ⊤ ∧ (D F).toReal = ∫ h, byShift F h := by
  have hp := measurePreserving_prod_add (volume : Measure ℝ) (volume : Measure ℝ)
  have he : MeasurableEmbedding (fun z : ℝ × ℝ => (z.1,z.1+z.2)) :=
    (MeasurableEquiv.shearAddRight ℝ).measurableEmbedding
  let G := fun z : ℝ × ℝ => energyDensity F (z.1,z.1+z.2)
  have hm : Measurable G := (energy_measurable hf).comp hp.measurable
  have hg (t h : ℝ) : G (t,h) = (F t - F (t+h))^2 * k h := shear_density F t h
  have hin (h : ℝ) : (∫ t, G (t,h)) = byShift F h := by
    simp only [hg, byShift, shiftEnergy, integral_mul_const]
  have hG : Integrable G plane := by
    refine (integrable_prod_iff' hm.aestronglyMeasurable).mpr ⟨Eventually.of_forall
      (fun h => ?_), ?_⟩
    · simp only [hg]
      exact (shift_l2 hf hi h).1.mul_const (k h)
    · have hn (t h : ℝ) : ‖G (t,h)‖ = G (t,h) := by
        rw [norm_eq_abs,abs_of_nonneg (energy_nonneg F (t,t+h))]
      simp_rw [hn,hin]
      exact hh
  refine ⟨(finite_iff hf).mpr ((hp.integrable_comp_emb he).mp hG), ?_⟩
  rw [← D_value hf, ← hp.integral_comp he (energyDensity F)]
  exact (integral_prod_symm _ hG).trans (by simp_rw [hin])

theorem k_tails :
    IntegrableOn k (Iio (-1)) ∧ IntegrableOn k (Ioi 1) ∧
    (∫ h in Iio (-1), k h) = primitive 1 ∧ (∫ h in Ioi 1, k h) = primitive 1 := by
  have he : (fun v => k (0-v)) = k := funext fun v => by rw [zero_sub,kernel_even]
  have hl := left_tail (t := 0) (b := -1) (by norm_num)
  have hr := right_tail (t := 0) (b := 1) zero_lt_one
  rw [he,zero_sub,neg_neg] at hl
  rw [he,sub_zero] at hr
  exact ⟨hl.1,hr.1,hl.2,hr.2⟩

theorem byShift_far {F : ℝ → ℝ} (hf : Measurable F)
    (hi : Integrable (fun x => F x^2)) (h : ℝ) :
    byShift F h ≤ (4 * ∫ t, F t^2) * k h :=
  mul_le_mul_of_nonneg_right (shift_l2 hf hi h).2 (k_nonneg _)

theorem byShift_near {F G : ℝ → ℝ} (hi : Integrable (fun x => F x^2))
    (hg : Continuous G) (hj : Integrable (fun x => G x^2))
    (hd : ∀ x, HasDerivAt F (G x) x) {h : ℝ} (hh : h ∈ Icc (-1 : ℝ) 1) :
    byShift F h ≤ cosh 1 * ∫ t, G t^2 := by
  refine (mul_le_mul_of_nonneg_right (shift_h1 hi hg hj hd h) (k_nonneg h)).trans ?_
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right (k_order (abs_le.mpr hh))
    (integral_nonneg fun _ => sq_nonneg _)

end DeGregorio.Ray

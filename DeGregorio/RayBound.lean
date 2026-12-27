module
public import DeGregorio.ShiftFormula
public import DeGregorio.RayPart

/-!
# Control by the first Sobolev norm

A quantitative continuity estimate for the common quadratic form,
with no weight assumption on the square of the profile.
-/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter
open scoped ENNReal
namespace DeGregorio.Ray

theorem split_bound {H : ℝ → ℝ} (hm : Measurable H) (hn : ∀ x, 0 ≤ H x)
    {A B : ℝ} (ha : ∀ x, H x ≤ A * k x) (hb : ∀ x ∈ Icc (-1 : ℝ) 1, H x ≤ B) :
    Integrable H ∧ (∫ x, H x) ≤ 2*B + 2*A*primitive 1 := by
  have far {s : Set ℝ} (hs : MeasurableSet s) (hi : IntegrableOn k s)
      (he : (∫ x in s, k x) = primitive 1) :
      IntegrableOn H s ∧ (∫ x in s, H x) ≤ A*primitive 1 := by
    have hh := hi.integrable.const_mul A
    have hI : IntegrableOn H s := hh.mono' hm.aestronglyMeasurable
      (Eventually.of_forall fun x => by rw [norm_eq_abs, abs_of_nonneg (hn x)]; exact ha x)
    rw [← he, ← integral_const_mul]
    exact ⟨hI,setIntegral_mono_on hI hh hs (fun x _ => ha x)⟩
  obtain ⟨h₁,e₁⟩ := far measurableSet_Iio k_tails.1 k_tails.2.2.1
  obtain ⟨h₃,e₃⟩ := far measurableSet_Ioi k_tails.2.1 k_tails.2.2.2
  have hB : IntegrableOn (fun _ : ℝ => B) (Icc (-1) 1) := integrableOn_const
  have h₂ : IntegrableOn H (Icc (-1) 1) := by
    refine hB.integrable.mono' hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    rw [norm_eq_abs,abs_of_nonneg (hn x)]
    exact hb x hx
  have e₂ := setIntegral_mono_on h₂ hB measurableSet_Icc hb
  rw [setIntegral_const, Real.volume_real_Icc_of_le (by norm_num : (-1:ℝ) ≤ 1),
    smul_eq_mul] at e₂
  have h₁₂ : IntegrableOn H (Iic 1) := by
    rw [← Iio_union_Icc_eq_Iic (by norm_num : (-1 : ℝ) ≤ 1)]
    exact h₁.union h₂
  have d₁ : Disjoint (Iio (-1 : ℝ)) (Icc (-1) 1) :=
    disjoint_left.mpr fun _ hx hy => (not_lt_of_ge hy.1) hx
  have d₂ : Disjoint (Iic (1 : ℝ)) (Ioi 1) :=
    disjoint_left.mpr fun _ hx hy => (not_lt_of_ge hx) hy
  have he := setIntegral_union d₁ measurableSet_Icc h₁ h₂
  have hf := setIntegral_union d₂ measurableSet_Ioi h₁₂ h₃
  rw [Iio_union_Icc_eq_Iic (by norm_num)] at he
  rw [Iic_union_Ioi,setIntegral_univ,he] at hf
  refine ⟨integrableOn_univ.mp (by rw [← Iic_union_Ioi (a := (1 : ℝ))]; exact h₁₂.union h₃),?_⟩
  rw [hf]
  linarith only [e₁,e₂,e₃]

theorem sobolev_control (F G : ℝ → ℝ) (hi : Integrable (fun x => F x ^ 2))
    (hg : Continuous G) (hj : Integrable (fun x => G x ^ 2))
    (hd : ∀ x, HasDerivAt F (G x) x) :
    D F ≠ ⊤ ∧ (D F).toReal ≤ 2 * cosh 1 * (∫ x, G x^2) +
      8 * (2 * sinh (1/2))⁻¹ * (∫ x, F x^2) := by
  have hf := (continuous_iff_continuousAt.mpr (fun x => (hd x).continuousAt)).measurable
  obtain ⟨hI,hB⟩ := split_bound (byShift_meas hf) (byShift_nonneg _)
    (byShift_far hf hi) (fun _ hx => byShift_near hi hg hj hd hx)
  obtain ⟨h,hE⟩ := shift_formula hf hi hI
  refine ⟨h,hE.le.trans (hB.trans_eq ?_)⟩
  unfold primitive
  ring

end DeGregorio.Ray

module
public import DeGregorio.SourceCost

/-!
# Integrating costs with a point-dependent gap

The dissipative term is a nonnegative extended integral. An
integrable upper bound at almost every outer point controls it
even if no common size for the gap is available.
-/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal
namespace DeGregorio.Flux

theorem integrate_cost {μ : Measure ℝ} {G : ℝ → ℝ} {W : ℝ → ℝ≥0∞} (hi : Integrable G μ)
    (h : ∀ᵐ y ∂μ, ∃ B : ℝ, 0 ≤ B ∧ W y = ENNReal.ofReal B ∧ B ≤ -(π * G y)) :
    (∫⁻ y, W y ∂μ) ≠ ⊤ ∧ (∫⁻ y, W y ∂μ).toReal ≤ -(π * ∫ y, G y ∂μ) := by
  have hp : ∀ᵐ y ∂μ, 0 ≤ -(π * G y) := by
    filter_upwards [h] with y hy
    obtain ⟨B,hB,_,he⟩ := hy
    exact hB.trans he
  have ht : (∫⁻ y, W y ∂μ) ≤ ∫⁻ y, ENNReal.ofReal (-(π * G y)) ∂μ := by
    refine lintegral_mono_ae ?_
    filter_upwards [h] with y hy
    obtain ⟨B,_,hB,he⟩ := hy
    exact hB.le.trans (ENNReal.ofReal_le_ofReal he)
  have hj : Integrable (fun y => -(π * G y)) μ := (hi.const_mul _).neg
  rw [← ofReal_integral_eq_lintegral_ofReal hj hp] at ht
  have he := (ENNReal.toReal_mono ENNReal.ofReal_ne_top ht).trans_eq
    (ENNReal.toReal_ofReal (integral_nonneg_of_ae hp))
  rw [integral_neg,integral_const_mul] at he
  exact ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top ht,he⟩

theorem Test.integrated_action {f Y M : ℝ → ℝ} {P : ℝ} (h : Test f P)
    (hf : ∀ x, 0 ≤ f x) (hm : ∀ y, 0 ≤ M y)
    (hg : ∀ y, 0 < M y → ∃ d : ℝ, 0 < d ∧ ∀ s, |s| ≤ d → f (Y y-s) = 0)
    (hi : Integrable (Function.uncurry fun y => action f (Y y) (M y))
      (periodMeasure.prod Ray.ray)) :
    let B := ∫⁻ y, rayCost f (Y y) (M y) ∂periodMeasure
    B ≠ ⊤ ∧ B.toReal ≤ -(π * ∫ y, ∫ r, action f (Y y) (M y) r ∂Ray.ray ∂periodMeasure) := by
  apply integrate_cost (G := fun y => ∫ r, action f (Y y) (M y) r ∂Ray.ray)
    hi.integral_prod_left
  filter_upwards [hi.prod_right_ae] with y hy
  exact h.action_bound hf (hm y) (hg y) hy

end DeGregorio.Flux

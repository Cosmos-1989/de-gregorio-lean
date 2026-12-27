module
public import DeGregorio.Laplace
public import Mathlib.Tactic.FunProp

/-!
# Absolute integrability before the Laplace exchange

The profiles in this file are the signed logarithmic derivatives. They
need only be measurable and integrable in the logarithmic coordinate.
The absolute triple integral is controlled by the product of L¹ norms.
-/

@[expose] public section
open Real Set MeasureTheory Function
namespace DeGregorio.Mixed

/-- A single signed Laplace amplitude in the logarithmic coordinate. -/
noncomputable def amplitude (f : ℝ → ℝ) (k ξ : ℝ) : ℝ :=
  ∫ u : ℝ, f u * pulse k ξ (exp u)

/-- Product measure in the two logarithmic variables. -/
noncomputable abbrev plane := (volume : Measure ℝ).prod (volume : Measure ℝ)

private noncomputable def mass (f g : ℝ → ℝ) (z : ℝ × ℝ) := f z.1 * g z.2
private noncomputable def freq (k h : ℝ) (z : ℝ × ℝ) := frequency k (exp z.1) (exp z.2) h
private noncomputable def joint (f g : ℝ → ℝ) (k h : ℝ) (z : ℝ × ℝ) (ξ : ℝ) :=
  mass f g z * freq k h z ξ

private theorem joint_norm (f g : ℝ → ℝ) {k h : ℝ} (hk : 0 < k) (hh : 0 ≤ h) (z : ℝ × ℝ) :
    (∫ ξ in Ioi (0 : ℝ), ‖joint f g k h z ξ‖) =
      |mass f g z| * W (exp z.1) (exp z.2) h ^ k := by
  rw [← laplace hk (exp_pos _) (exp_pos _) hh, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro ξ hξ
  unfold joint freq
  dsimp only
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (frequency_nonneg hk (exp_pos _) (exp_pos _) hξ h)]

private theorem joint_measurable {f g : ℝ → ℝ} (mf : Measurable f)
    (mg : Measurable g) (k h : ℝ) : Measurable (uncurry (joint f g k h)) := by
  unfold uncurry joint mass freq frequency pulse
  fun_prop

/-- Fubini is justified before any signed comparison. -/
theorem joint_integrable {f g : ℝ → ℝ} (mf : Measurable f) (mg : Measurable g)
    (hf : Integrable f) (hg : Integrable g) {k h : ℝ} (hk : 0 < k) (hh : 0 ≤ h) :
    Integrable (uncurry (fun z : ℝ × ℝ => fun ξ =>
      (f z.1 * g z.2) * frequency k (exp z.1) (exp z.2) h ξ))
      (plane.prod (volume.restrict (Ioi (0 : ℝ)))) := by
  change Integrable (uncurry (joint f g k h)) _
  have hm : AEStronglyMeasurable (uncurry (joint f g k h))
      (plane.prod (volume.restrict (Ioi (0 : ℝ)))) :=
    (joint_measurable mf mg k h).aestronglyMeasurable
  refine (integrable_prod_iff hm).mpr ⟨Filter.Eventually.of_forall (fun z => ?_), ?_⟩
  · exact (frequency_integrable hk (exp_pos z.1) (exp_pos z.2) hh).integrable.const_mul
      (mass f g z)
  · refine (hf.mul_prod hg).norm.mono' hm.norm.integral_prod_right'
      (Filter.Eventually.of_forall (fun z => ?_))
    change ‖∫ ξ in Ioi (0 : ℝ), ‖joint f g k h z ξ‖‖ ≤ ‖mass f g z‖
    have hw := W_pos (exp_pos z.1) (exp_pos z.2) hh
    have hle := W_le_half (exp_pos z.1) (exp_pos z.2) hh
    have hk' := Real.rpow_le_one hw.le (hle.trans (by norm_num)) hk.le
    rw [joint_norm f g hk hh, Real.norm_of_nonneg (by positivity), Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) hk'

private theorem joint_factor (f g : ℝ → ℝ) (k h ξ : ℝ) :
    (∫ z, joint f g k h z ξ ∂plane) =
      exp (-ξ * h) * amplitude f k ξ * amplitude g k ξ / (Gamma k * ξ) := by
  calc
    _ = ∫ z : ℝ × ℝ, (exp (-ξ * h) / (Gamma k * ξ)) *
          ((f z.1 * pulse k ξ (exp z.1)) * (g z.2 * pulse k ξ (exp z.2))) ∂plane := by
      refine integral_congr_ae (Filter.Eventually.of_forall (fun z => ?_))
      unfold joint freq frequency mass
      ring
    _ = _ := by
      rw [integral_const_mul, integral_prod_mul (fun u => f u * pulse k ξ (exp u))
        (fun v => g v * pulse k ξ (exp v))]
      unfold amplitude
      ring

/-- The shift can be zero. Both the signed identity and absolute convergence
are conclusions. No assumption on the Laplace amplitudes is used. -/
theorem exchange {f g : ℝ → ℝ} (mf : Measurable f) (mg : Measurable g)
    (hf : Integrable f) (hg : Integrable g) {k h : ℝ} (hk : 0 < k) (hh : 0 ≤ h) :
    IntegrableOn (fun ξ => exp (-ξ * h) * amplitude f k ξ * amplitude g k ξ /
      (Gamma k * ξ)) (Ioi (0 : ℝ)) ∧
    (∫ z : ℝ × ℝ, f z.1 * g z.2 * W (exp z.1) (exp z.2) h ^ k ∂plane) =
    ∫ ξ in Ioi (0 : ℝ), exp (-ξ * h) * amplitude f k ξ * amplitude g k ξ /
      (Gamma k * ξ) := by
  have hi : Integrable (uncurry (joint f g k h))
      (plane.prod (volume.restrict (Ioi (0 : ℝ)))) :=
    joint_integrable mf mg hf hg hk hh
  constructor
  · exact hi.integral_prod_right.congr
      (Filter.Eventually.of_forall (fun ξ => joint_factor f g k h ξ))
  · calc
      _ = ∫ z, ∫ ξ in Ioi (0 : ℝ), joint f g k h z ξ ∂volume ∂plane := by
        refine integral_congr_ae (Filter.Eventually.of_forall (fun z => ?_))
        unfold joint mass freq
        dsimp only
        rw [integral_const_mul, laplace hk (exp_pos _) (exp_pos _) hh]
      _ = _ := by
        rw [integral_integral_swap hi]
        exact integral_congr_ae (Filter.Eventually.of_forall (fun ξ => joint_factor f g k h ξ))

end DeGregorio.Mixed

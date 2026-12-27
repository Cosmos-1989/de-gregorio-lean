module
public import DeGregorio.Interior

/-!
# The far end of a band

Use reciprocal cutoffs to obtain estimates at both ends with a
single positive parameter. The large-separation cost only uses
the bounds on the two fields and the strain.
-/

@[expose] public section
noncomputable section
open Real Set MeasureTheory
namespace DeGregorio.Flux

theorem reciprocal {a : ℝ} (ha : a ∈ Ioc (0 : ℝ) 1) : a ≤ a⁻¹ :=
  ha.2.trans (one_le_inv₀ ha.1 |>.mpr ha.2)

theorem fourth_eval {a : ℝ} (ha : 0 < a) :
    (∫ r in Ioi a⁻¹, ((r : ℝ)^4)⁻¹) = a^3 / 3 := by
  have he := integral_Ioi_rpow_of_lt (a := -(4 : ℝ)) (by norm_num) (inv_pos.mpr ha)
  refine (setIntegral_congr_fun measurableSet_Ioi
    (f := fun r : ℝ => (r^4)⁻¹) (g := fun r : ℝ => r ^ (-(4 : ℝ))) ?_).trans (he.trans ?_)
  · intro r hr
    dsimp only
    rw [Real.rpow_neg ((inv_pos.mpr ha).trans hr).le, Real.rpow_ofNat]
  rw [show -(4 : ℝ) + 1 = -3 by norm_num, rpow_neg (inv_pos.mpr ha).le, rpow_ofNat,
    inv_pow, inv_inv]
  ring

theorem tail_error {F : ℝ → ℝ} {a K : ℝ} (ha : a ∈ Ioc (0 : ℝ) 1)
    (hi : IntegrableOn F (Ioi a)) (hb : ∀ r, 0 < r → ‖F r‖ ≤ K * (r^4)⁻¹) :
    |(∫ r in a..a⁻¹, F r) - ∫ r in Ioi a, F r| ≤ K * (a^3/3) := by
  have hl := reciprocal ha
  have hℓ := hi.mono_set (show Ioc a a⁻¹ ⊆ Ioi a from Ioc_subset_Ioi_self)
  have hr := hi.mono_set (Ioi_subset_Ioi hl)
  have hd : Disjoint (Ioc a a⁻¹) (Ioi a⁻¹) := disjoint_left.mpr fun _ hx hy =>
    (not_lt_of_ge hx.2) hy
  rw [intervalIntegral.integral_of_le hl, ← Ioc_union_Ioi_eq_Ioi hl,
    setIntegral_union hd measurableSet_Ioi hℓ hr, sub_add_cancel_left, abs_neg,
    ← norm_eq_abs, ← fourth_eval ha.1, ← integral_const_mul]
  exact (norm_integral_le_integral_norm _).trans
    (setIntegral_mono_on hr.integrable.norm
      ((fourth_integrable (inv_pos.mpr ha.1)).integrable.const_mul _) measurableSet_Ioi
      (fun r hx => hb r ((inv_pos.mpr ha.1).trans hx)))

theorem boundary_far {f u : ℝ → ℝ} {M U : ℝ} (hf : Continuous f) (hu : Continuous u)
    (hb : ∀ x, |f x| ≤ M) (hd : ∀ x, |u x| ≤ U) (a : ℝ) :
    |boundary f u a⁻¹| ≤ ((U+U) * (M^2 * (2*π))) * a^4 := by
  have hc : Continuous (fun x => u (x+a⁻¹) - u x) := by fun_prop
  have hm := moment_bound hf hc (fun x => (abs_sub _ _).trans
    (add_le_add (hd (x+a⁻¹)) (hd x))) a⁻¹
  have he : boundary f u a⁻¹ = moment f (fun x => u (x+a⁻¹) - u x) a⁻¹ / (a⁻¹)^4 := by
    unfold boundary moment
    rw [intervalIntegral.integral_div]
    congr 1
    apply intervalIntegral.integral_congr
    exact fun x _ => mul_comm _ _
  have hh := (abs_nonneg _).trans (hd 0)
  rw [he,abs_div, abs_of_nonneg (show 0 ≤ (a⁻¹)^4 by positivity), inv_pow, div_inv_eq_mul]
  exact mul_le_mul_of_nonneg_right (hm.trans (mul_le_mul_of_nonneg_left
    ((le_abs_self _).trans (mass_bound hb _)) (add_nonneg hh hh))) (by positivity)

theorem interior_far {f Q : ℝ → ℝ} {B M P a : ℝ} (h : Profile f B)
    (hq : Half Q P) (hb : ∀ x, |f x| ≤ M) (ha : a ∈ Ioc (0 : ℝ) 1) :
    |(∫ r in a..a⁻¹, inner f Q r) - interior f Q a| ≤ farCost M P * (a^3/3) :=
  tail_error ha ((h.inner_integrable hq).mono_set (Ioi_subset_Ioi ha.1.le))
    (fun _ hr => (inner_bound _ _ _).trans (far_bound h.diff.continuous hb hq hr))

theorem mass_far {f : ℝ → ℝ} {B M a : ℝ} (h : Profile f B)
    (hb : ∀ x, |f x| ≤ M) (ha : a ∈ Ioc (0 : ℝ) 1) :
    |(∫ r in a..a⁻¹, mass f r / r^4) - ordered f a| ≤ (M^2 * (2*π)) * (a^3/3) := by
  rw [h.ordered_eq ha.1]
  refine tail_error ha (fourth_tail ha.1 (mass_cont h.diff.continuous) (mass_bound hb))
    (fun r hr => ?_)
  rw [norm_eq_abs, abs_div, abs_of_pos (pow_pos hr _), div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right (mass_bound hb r) (by positivity)

end DeGregorio.Flux

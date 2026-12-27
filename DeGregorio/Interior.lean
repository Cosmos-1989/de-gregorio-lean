module
public import DeGregorio.Marginal

/-!
# Absolute convergence of the interior term and the cutoff error
-/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Flux

def inner (f Q : ℝ → ℝ) (r : ℝ) := ∫ x, density f Q x r ∂periodMeasure
def interior (f Q : ℝ → ℝ) (a : ℝ) := ∫ r in Ioi a, inner f Q r

theorem root_integrable {a : ℝ} (ha : 0 ≤ a) :
    IntegrableOn (fun r : ℝ => r ^ (-(1/2) : ℝ)) (Ioc 0 a) :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le ha).mp
    (intervalIntegral.intervalIntegrable_rpow' (by norm_num))

theorem root_eval {a : ℝ} (ha : 0 ≤ a) :
    (∫ r in Ioc (0 : ℝ) a, r ^ (-(1/2) : ℝ)) = 2 * √a := by
  rw [← intervalIntegral.integral_of_le ha, integral_rpow (Or.inl (by norm_num)),
    show -(1/2:ℝ)+1 = 1/2 by norm_num, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
    sqrt_zero]
  ring

theorem inner_bound (f Q : ℝ → ℝ) (r : ℝ) : ‖inner f Q r‖ ≤ major f Q r :=
  norm_integral_le_integral_norm _

namespace Profile
variable {f Q : ℝ → ℝ} {B P : ℝ} (h : Profile f B) (hq : Half Q P)
include h hq

theorem absolute : IntegrableOn (major f Q) (Ioi 0) := by
  have hm := major_meas h.diff.continuous hq.cont
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one, integrableOn_union]
  constructor
  · refine ((root_integrable zero_le_one).integrable.const_mul (nearCost B P)).mono'
      hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    rw [norm_eq_abs, abs_of_nonneg (major_nonneg f Q r)]
    exact near_bound h hq hr
  · refine ((fourth_integrable zero_lt_one).integrable.const_mul
      (farCost (supNorm f) P)).mono' hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    rw [norm_eq_abs, abs_of_nonneg (major_nonneg f Q r)]
    exact far_bound h.diff.continuous (supNorm_bound h.diff.continuous h.periodic)
      hq (zero_lt_one.trans hr)

theorem product : Integrable (Function.uncurry (density f Q))
    (periodMeasure.prod (volume.restrict (Ioi 0))) := by
  refine (integrable_prod_iff' (density_meas h.diff.continuous hq.cont).aestronglyMeasurable).mpr
    ⟨Eventually.of_forall (fun r => ?_), h.absolute hq⟩
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le two_pi_pos.le).mp
    ((density_cont h.diff.continuous hq.cont r).intervalIntegrable _ _)

theorem inner_integrable : IntegrableOn (inner f Q) (Ioi 0) :=
  (h.product hq).integral_prod_right

theorem interior_order {a : ℝ} (ha : 0 ≤ a) :
    (∫ x in (0 : ℝ)..2*π, ∫ r in Ioi a, density f Q x r) = interior f Q a := by
  have hi : Integrable (Function.uncurry (density f Q))
      (periodMeasure.prod (volume.restrict (Ioi a))) := by
    refine (integrable_prod_iff' (density_meas h.diff.continuous hq.cont).aestronglyMeasurable).mpr
      ⟨Eventually.of_forall (fun r => ?_), (h.absolute hq).mono_set (Ioi_subset_Ioi ha)⟩
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le two_pi_pos.le).mp
      ((density_cont h.diff.continuous hq.cont r).intervalIntegrable _ _)
  rw [intervalIntegral.integral_of_le two_pi_pos.le]
  exact integral_integral_swap hi

theorem interior_estimate {a : ℝ} (ha : a ∈ Ioc (0 : ℝ) 1) :
    |interior f Q a - interior f Q 0| ≤ nearCost B P * (2 * √a) := by
  have hi := h.inner_integrable hq
  have hh := hi.mono_set (show Ioc 0 a ⊆ Ioi 0 from Ioc_subset_Ioi_self)
  have hd : Disjoint (Ioc 0 a) (Ioi a) := disjoint_left.mpr fun _ hx hy =>
    (not_lt_of_ge hx.2) hy
  rw [interior, interior, ← Ioc_union_Ioi_eq_Ioi ha.1.le,
    setIntegral_union hd measurableSet_Ioi hh (hi.mono_set (Ioi_subset_Ioi ha.1.le)),
    sub_add_cancel_right, abs_neg, ← norm_eq_abs, ← root_eval ha.1.le, ← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans
    (setIntegral_mono_on hh.integrable.norm
      ((root_integrable ha.1.le).integrable.const_mul _) measurableSet_Ioc (fun r hr => ?_))
  exact (inner_bound f Q r).trans (near_bound h hq ⟨hr.1, hr.2.trans ha.2⟩)

theorem interior_limit : Tendsto (interior f Q) (𝓝[>] 0) (𝓝 (interior f Q 0)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have ht : Tendsto (fun r : ℝ => nearCost B P * (2 * √r)) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun r : ℝ => nearCost B P * (2 * √r)) := by fun_prop
    simpa using hc.continuousWithinAt (x := 0) (s := Ioi 0) |>.tendsto
  refine squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) ?_ ht
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with a ha
  rw [norm_eq_abs]
  exact h.interior_estimate hq ha

end Profile
end DeGregorio.Flux

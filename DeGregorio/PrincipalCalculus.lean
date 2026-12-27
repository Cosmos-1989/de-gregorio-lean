module
public import DeGregorio.PrincipalRows

/-!
# Linear operations on principal values

Integrability on punctured sets is part of the hypothesis. Thus
linearity at finite cutoff does not require integrability at the pole.
-/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Ray

theorem puncture_meas (r a : ℝ) : MeasurableSet (puncture r a) :=
  measurableSet_Ioi.inter (measurableSet_lt measurable_const
    (continuous_id.sub continuous_const).abs.measurable)

namespace IsPV
variable {f g : ℝ → ℝ} {r x y : ℝ}

theorem unique (h : IsPV f r x) (k : IsPV f r y) : x = y :=
  tendsto_nhds_unique h.2 k.2

theorem congr (h : IsPV f r x) (e : ∀ s : ℝ, 0 < s → s ≠ r → f s = g s) :
    IsPV g r x := by
  have he {a : ℝ} (ha : 0 < a) : f =ᵐ[volume.restrict (puncture r a)] g := by
    filter_upwards [ae_restrict_mem (puncture_meas r a)] with s hs
    exact e s hs.1 (sub_ne_zero.mp (abs_pos.mp (ha.trans hs.2)))
  constructor
  · filter_upwards [self_mem_nhdsWithin,h.1] with a ha hi
    exact (integrable_congr (he ha)).mp hi
  apply h.2.congr'
  filter_upwards [self_mem_nhdsWithin] with a ha
  exact integral_congr_ae (he ha)

theorem sub (h : IsPV f r x) (k : IsPV g r y) :
    IsPV (fun s => f s - g s) r (x-y) := by
  constructor
  · filter_upwards [h.1,k.1] with a ha hb
    exact ha.integrable.sub hb.integrable
  apply (h.2.sub k.2).congr'
  filter_upwards [h.1,k.1] with a ha hb
  exact (integral_sub ha.integrable hb.integrable).symm

theorem scale (h : IsPV f r x) (c : ℝ) :
    IsPV (fun s => c * f s) r (c*x) := by
  constructor
  · filter_upwards [h.1] with a ha
    exact ha.integrable.const_mul _
  apply (h.2.const_mul c).congr'
  filter_upwards with a
  rw [integral_const_mul]

theorem regular (h : IntegrableOn f (Ioi 0)) (r : ℝ) :
    IsPV f r (∫ s in Ioi (0:ℝ), f s) := by
  let S := fun a => {s : ℝ | a < |s-r|}
  have hm (a : ℝ) : MeasurableSet (S a) :=
    measurableSet_lt measurable_const (continuous_id.sub continuous_const).abs.measurable
  refine ⟨Eventually.of_forall fun _ => h.mono_set inter_subset_left,?_⟩
  change Tendsto (fun a => ∫ s in Ioi 0 ∩ S a, f s) _ _
  simp_rw [← setIntegral_indicator (hm _)]
  refine tendsto_integral_filter_of_dominated_convergence (fun s => ‖f s‖)
    (Eventually.of_forall fun a => h.integrable.aestronglyMeasurable.indicator (hm a))
    (Eventually.of_forall fun _ => Eventually.of_forall fun _ => norm_indicator_le_norm_self _ _)
    h.integrable.norm ?_
  filter_upwards [ray.ae_ne r] with s hs
  apply tendsto_const_nhds.congr'
  filter_upwards [Ioo_mem_nhdsGT (abs_pos.mpr (sub_ne_zero.mpr hs))] with a ha
  exact (indicator_of_mem (show s ∈ S a from ha.2) f).symm

end IsPV
end DeGregorio.Ray

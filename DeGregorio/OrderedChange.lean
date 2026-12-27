module
public import DeGregorio.BandErrors

/-!
# The change of the ordered finite part

On a compact time strip the work on reciprocal bands converges
uniformly. Since the unrenormalized difference has a finite limit,
the coefficients of the two logarithms must agree. This also proves
conservation of the crossing sum without choosing any zero labels.
-/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Flux

theorem log_rigidity {c L : ℝ}
    (h : Tendsto (fun a : ℝ => c * log (1/a)) (𝓝[>] 0) (𝓝 L)) : c = 0 := by
  have hl : Tendsto (fun a : ℝ => log (1/a)) (𝓝[>] 0) atTop := by
    simpa only [one_div,Function.comp_def] using
      Real.tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))
  have hd : Tendsto (fun _ : ℝ => c) (𝓝[>] 0) (𝓝 0) := by
    apply (h.div_atTop hl).congr'
    filter_upwards [hl.eventually (eventually_gt_atTop 0)] with a ha
    exact mul_div_cancel_right₀ _ (ne_of_gt ha)
  exact tendsto_nhds_unique tendsto_const_nhds hd

namespace Transport
variable {v u : Field} {s t : ℝ} (h : Transport v u s t)
include h

theorem restrict {a b : ℝ} (ha : a ∈ uIcc s t) (hb : b ∈ uIcc s t) :
    Transport v u a b :=
  ⟨h.scalar,h.vel,h.per,h.uper,fun τ hτ => h.equation τ (uIcc_subset_uIcc ha hb hτ)⟩

theorem work_uniform :
    TendstoUniformlyOn (fun a τ => work (v τ) (u τ) a a⁻¹)
      (fun τ => rate (v τ) (u τ)) (𝓝[>] 0) (uIcc s t) := by
  obtain ⟨K,hK⟩ := h.envelope
  refine Metric.tendstoUniformlyOn_iff.mpr (fun ε hε => ?_)
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one,
    (workError_limit K).eventually_lt_const hε] with a ha he
  intro τ hτ
  rw [Real.dist_eq,abs_sub_comm]
  exact ((hK τ hτ).work_bound ha).trans_lt he

theorem rate_continuous : ContinuousOn (fun τ => rate (v τ) (u τ)) (uIcc s t) := by
  apply h.work_uniform.continuousOn
  apply Eventually.frequently
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with a ha
  exact (h.work_cont ha.1 (reciprocal ha)).continuousOn

theorem work_limit :
    Tendsto (fun a => ∫ τ in s..t, work (v τ) (u τ) a a⁻¹)
      (𝓝[>] 0) (𝓝 (∫ τ in s..t, rate (v τ) (u τ))) := by
  obtain ⟨K,hK⟩ := h.envelope
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have ht : Tendsto (fun a => workError K a * |t-s|) (𝓝[>] 0) (𝓝 0) := by
    simpa using (workError_limit K).mul_const |t-s|
  refine squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) ?_ ht
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with a ha
  rw [← intervalIntegral.integral_sub
    ((h.work_cont ha.1 (reciprocal ha)).intervalIntegrable _ _)
    h.rate_continuous.intervalIntegrable]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro τ hτ
  rw [norm_eq_abs]
  exact (hK τ (uIoc_subset_uIcc hτ)).work_bound ha

theorem renorm_change {a : ℝ} (ha : a ∈ Ioc (0 : ℝ) 1) :
    renorm (v t) a - renorm (v s) a =
      (∫ τ in s..t, work (v τ) (u τ) a a⁻¹) -
        (logCoeff (v t) - logCoeff (v s)) * log (1/a) := by
  rw [← h.band_formula ha.1 (reciprocal ha), renorm, renorm]
  ring

theorem renorm_difference :
    Tendsto (fun a => renorm (v t) a - renorm (v s) a)
      (𝓝[>] 0) (𝓝 (energy (v t) - energy (v s))) := by
  obtain ⟨_,hK⟩ := h.envelope
  exact (hK t right_mem_uIcc).scalar.renorm_limit.sub
    (hK s left_mem_uIcc).scalar.renorm_limit

theorem invariant : logCoeff (v t) = logCoeff (v s) := by
  apply sub_eq_zero.mp
  apply log_rigidity (L := (∫ τ in s..t, rate (v τ) (u τ)) - (energy (v t) - energy (v s)))
  apply (h.work_limit.sub h.renorm_difference).congr'
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with a ha
  rw [h.renorm_change ha,sub_sub_cancel]

theorem energy_change : energy (v t) - energy (v s) = ∫ τ in s..t, rate (v τ) (u τ) := by
  refine tendsto_nhds_unique h.renorm_difference (h.work_limit.congr' ?_)
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with a ha
  rw [h.renorm_change ha,h.invariant,sub_self,zero_mul,sub_zero]

end Transport
end DeGregorio.Flux

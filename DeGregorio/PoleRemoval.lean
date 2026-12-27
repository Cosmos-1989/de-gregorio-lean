module
public import DeGregorio.PhysicalCut

/-!
# Recovering a physical principal value from a subtracted integrand

The same odd pole occurs in the one-sided and ordered kernels.
Subtract the value at the pole only from that term. The integrable
logarithmic remainder is left unchanged.
-/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Ray

theorem kept_limit {f : ℝ → ℝ} (hi : Integrable f) :
    Tendsto (fun u => ∫ h in kept u, f h) (𝓝[>] 0) (𝓝 (∫ h, f h)) := by
  simp_rw [← integral_indicator (kept_meas _)]
  refine tendsto_integral_filter_of_dominated_convergence (fun h => ‖f h‖)
    (Eventually.of_forall fun u => hi.aestronglyMeasurable.indicator (kept_meas u))
    (Eventually.of_forall fun u => Eventually.of_forall fun h => ?_) hi.norm ?_
  · exact norm_indicator_le_norm_self _ _
  filter_upwards [volume.ae_ne (0:ℝ)] with h hh
  have hp := abs_pos.mpr (sub_ne_zero.mpr (show exp h ≠ 1 from
    fun he => hh (exp_injective (he.trans exp_zero.symm))))
  apply tendsto_const_nhds.congr'
  filter_upwards [Ioo_mem_nhdsGT hp] with u hu
  exact (indicator_of_mem (show h ∈ kept u from hu.2) f).symm

theorem removed_limit {f : ℝ → ℝ} (hi : Integrable f) (x : ℝ) :
    (∀ᶠ u in 𝓝[>] (0:ℝ), IntegrableOn (fun h => f h + x * primitive h) (kept u)) ∧
    Tendsto (fun u => ∫ h in kept u, f h + x * primitive h) (𝓝[>] 0)
      (𝓝 (∫ h, f h)) := by
  constructor
  · filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0:ℝ) < 1/2)] with u hu
    exact hi.integrableOn.integrable.add ((pole_truncated hu).1.integrable.const_mul _)
  have ht := (kept_limit hi).add (pole_limit.const_mul x)
  rw [mul_zero,add_zero] at ht
  apply ht.congr'
  filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0:ℝ) < 1/2)] with u hu
  rw [integral_add hi.integrableOn ((pole_truncated hu).1.integrable.const_mul x),
    integral_const_mul]

theorem Correction.oriented_int {m : ℕ} {P : ℝ → ℝ} (c : Correction m P) :
    Integrable (oriented m P) := by
  have hi : IntegrableOn (oriented m P) (Ioi 0) := by
    have he : combo m P 0 = oriented m P := by funext h; simp [combo]
    rw [← he]
    exact c.combo_integrable 0
  have hj : IntegrableOn (fun x => oriented m P (-x)) (Ioi 0) := by
    have he := (c.combo_integrable 1).integrable.sub hi.integrable
    have hq : combo m P 1 - oriented m P = fun x => oriented m P (-x) := by
      funext h
      simp [combo]
    rw [hq] at he
    exact he
  have hm := Measure.measurePreserving_neg (volume : Measure ℝ)
  have hn : MeasurableEmbedding (Neg.neg : ℝ → ℝ) :=
    (MeasurableEquiv.neg ℝ).measurableEmbedding
  have hs : (Neg.neg : ℝ → ℝ) ⁻¹' (Iio 0) = Ioi 0 := by ext x; simp
  apply integrableOn_univ.mp
  rw [← Iic_union_Ioi (a := (0:ℝ)),integrableOn_union,integrableOn_Iic_iff_integrableOn_Iio,
    ← hm.integrableOn_comp_preimage hn,hs]
  exact ⟨hj,hi⟩

end DeGregorio.Ray

module
public import DeGregorio.CorrelationIdentity
public import DeGregorio.PeriodicHilbert

/-!
# Exchanging separation and space at positive cutoffs

The positively oriented increments in the odd correlation are the
negatives of the increments in the Hilbert kernel.
-/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Fisher
open Line

variable {f g : ℝ → ℝ} {a b P : ℝ}

theorem band_swap (hf : Continuous f) (hg : Flux.Test g P) (ha : 0 < a) (hab : a ≤ b) :
    (∫ r in a..b, oddCorr f g r / r) =
      -(∫ x in (0:ℝ)..2*π, |f x| * (band g b x - band g a x)) := by
  let F := fun r x => |f x| * delta g x r
  have hc : ContinuousOn (Function.uncurry F) ((uIcc a b) ×ˢ (uIcc (0:ℝ) (2*π))) := by
    have hg' := hg.cont
    have hn : ∀ p ∈ ((uIcc a b) ×ˢ (uIcc (0:ℝ) (2*π))), p.1 ≠ 0 := by
      rw [uIcc_of_le hab]
      exact fun p hp => (ha.trans_le hp.1.1).ne'
    have hd : Continuous (fun p : ℝ × ℝ => g (p.2-p.1) - g (p.2+p.1)) := by fun_prop
    exact (hf.abs.comp continuous_snd).continuousOn.mul
      (hd.continuousOn.div continuousOn_fst hn)
  have he : (∫ r in a..b, ∫ x in (0:ℝ)..2*π, F r x) =
      ∫ x in (0:ℝ)..2*π, ∫ r in a..b, F r x := by
    apply intervalIntegral_intervalIntegral_swap
    exact (hc.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)
  have hx (r : ℝ) : oddCorr f g r / r = -(∫ x in (0:ℝ)..2*π, F r x) := by
    rw [oddCorr,← intervalIntegral.integral_div,← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr ?_
    intro x _
    dsimp only [F,delta]
    rw [← mul_div_assoc,← neg_div,← mul_neg,neg_sub]
  have hr (x : ℝ) : (∫ r in a..b, F r x) = |f x| * (band g b x - band g a x) := by
    unfold F
    rw [intervalIntegral.integral_const_mul,band,band,
      ← intervalIntegral.integral_add_adjacent_intervals
        (hg.regular.delta_int x 0 a) (hg.regular.delta_int x a b),add_sub_cancel_left]
  simp_rw [hx,intervalIntegral.integral_neg,he,hr]

theorem band_pair_limit (hf : SmoothDatum f) (hg : Flux.Test g P) :
    Tendsto (fun b => ∫ x in (0:ℝ)..2*π, |f x| * (band g b x - band g b⁻¹ x)) atTop
      (𝓝 (∫ x in (0:ℝ)..2*π, |f x| * transform g x)) := by
  have hP := hg.nonneg
  have ht : 0 ≤ tailCost P := by unfold tailCost; positivity
  simp only [intervalIntegral.integral_of_le two_pi_pos.le]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun _ => supNorm f * (tailCost P + (tailCost P + 2*P) + 2*P))
    ?_ ?_ (integrable_const _) ?_
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with b hb
    exact (hf.1.continuous.abs.mul ((hg.regular.band_cont hb).sub
      (hg.regular.band_cont (inv_nonneg.mpr hb)))).aestronglyMeasurable
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with b hb
    have hp := zero_lt_one.trans_le hb
    have hi := inv_le_one_of_one_le₀ hb
    filter_upwards with x
    have hv := (hg.approximation x hp).trans (div_le_self ht hb)
    have hj := hg.transform_bound x
    have hw := (hg.regular.band_bound x (inv_nonneg.mpr hp.le)).trans
      (mul_le_of_le_one_right (by positivity) hi)
    rw [norm_eq_abs,abs_mul,abs_abs]
    refine mul_le_mul (supNorm_bound hf.1.continuous hf.2 x) ?_ (abs_nonneg _) ?_
    · rw [abs_sub_comm] at hv
      exact (abs_sub_le _ (transform g x) _).trans
        ((add_le_add hv ((abs_sub _ _).trans (add_le_add hj hw))).trans_eq (by ring))
    exact (abs_nonneg _).trans (supNorm_bound hf.1.continuous hf.2 x)
  filter_upwards with x
  have he := (hg.transform_limit x).sub ((hg.regular.band_small x).comp tendsto_inv_atTop_nhdsGT_zero)
  rw [sub_zero] at he
  exact he.const_mul _

end DeGregorio.Fisher

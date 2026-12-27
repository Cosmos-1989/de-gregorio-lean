module
public import DeGregorio.HardyWindow

/-!
# The endpoint of the Hardy inequality

The threshold is the absolute slope divided by the Lipschitz
constant of the derivative. It vanishes at every degenerate
zero. In this case no lower cutoff survives in the estimate.
-/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Hardy
open Fisher

variable {f : ℝ → ℝ} {B b : ℝ} (hf : SmoothDatum f) (hp : Flux.Profile f B)
  (hz : f 0 = 0)

theorem start_nonneg (f : ℝ → ℝ) {B : ℝ} (hp : 0 < B) : 0 ≤ start f B :=
  div_nonneg (abs_nonneg _) hp.le

include hp in
theorem start_eq : B * start f B = |deriv f 0| := mul_div_cancel₀ _ hp.pos.ne'

include hp hz in
theorem start_le (hb : 0 < b) (he : f b = 0) : start f B ≤ b := by
  rw [start,div_le_iff₀ hp.pos,mul_comm]
  simpa only [sub_zero] using (hp.gap hz he hb).2

include hf hp hz

theorem flat_endpoint (hs : deriv f 0 = 0) (hb : 0 < b) :
    (∫ t in (0:ℝ)..b, weight f t) ≤ ∫ t in (0:ℝ)..b, capped f B t := by
  have he : ∀ᶠ a in 𝓝[>] (0:ℝ), a ∈ uIcc 0 b ∧ b ∈ uIcc 0 b := by
    rw [uIcc_of_le hb.le]
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hb)]
      with a ha h
    exact ⟨⟨le_of_lt ha,le_of_lt h⟩,right_mem_Icc.mpr hb.le⟩
  have hl := trim_limit (degenerate_int hf hp hz hs hb.le)
    (tendsto_id.mono_left nhdsWithin_le_nhds) tendsto_const_nhds he
  have hu := trim_limit (capped_int hf.1.continuous hp.pos.le hb.le)
    (tendsto_id.mono_left nhdsWithin_le_nhds) tendsto_const_nhds he
  have hv : Tendsto (fun a => 2*(|deriv f 0| + B*a)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have hc : Continuous (fun a => 2*(|deriv f 0| + B*a)) := by fun_prop
    simpa only [hs,abs_zero,mul_zero,add_zero] using
      (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have ht := hu.add hv
  rw [add_zero] at ht
  refine le_of_tendsto_of_tendsto hl ht ?_
  filter_upwards [he,self_mem_nhdsWithin] with a ha h
  exact window hf hp hz h (by simpa [start,hs] using le_of_lt h) (by
    rw [uIcc_of_le hb.le] at ha; exact ha.1.2)

theorem endpoint (hb : 0 < b) (hd : start f B ≤ b) :
    IntervalIntegrable (weight f) volume (start f B) b ∧
      (∫ t in start f B..b, weight f t) ≤ (∫ t in (0:ℝ)..b, capped f B t) + 4*|deriv f 0| := by
  by_cases hs : deriv f 0 = 0
  · rw [show start f B = 0 by simp [start,hs],hs,abs_zero,mul_zero,add_zero]
    exact ⟨degenerate_int hf hp hz hs hb.le,flat_endpoint hf hp hz hs hb⟩
  have ha : 0 < start f B := div_pos (abs_pos.mpr hs) hp.pos
  have hv := window hf hp hz ha le_rfl hd
  rw [start_eq hp] at hv
  have he := intervalIntegral.integral_mono_interval ha.le hd le_rfl
    (Eventually.of_forall (capped_nonneg f hp.pos.le))
    (capped_int hf.1.continuous hp.pos.le hb.le)
  exact ⟨(weight_cont hf ha).intervalIntegrable_of_Icc hd,by linarith only [he,hv]⟩

end DeGregorio.Hardy

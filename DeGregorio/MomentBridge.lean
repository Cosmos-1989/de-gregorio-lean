module
public import DeGregorio.MomentWindow

/-!
# Linking the periodic strain to two physical principal values

At each fixed inner cutoff the combined kernel is integrable at
infinity on each ray. Only then are the inner cutoffs removed.
-/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Moment
open Ray Line
variable {f : ℝ → ℝ} {r a b P y z : ℝ}

theorem window_halves (hf : Continuous f) (ha : 0 < a) (hr : 0 < r) (hb : 0 ≤ b) :
    endpoint (window f (r-b) (r+b) a) r =
      (∫ s in (0:ℝ)..(b+r), chopped f r a s) +
      (∫ s in (0:ℝ)..(b-r), chopped (flipped f) (-r) a s) := by
  rw [window_endpoint hf ha hr hb,← intervalIntegral.integral_add_adjacent_intervals
    (chopped_interval hf ha r (r-b) 0) (chopped_interval hf ha r 0 (r+b)),add_comm]
  have he := intervalIntegral.integral_comp_neg (a := 0) (b := b-r) (chopped f r a)
  simp only [chop_flip,neg_zero,neg_sub] at he
  rw [he,add_comm r b]

theorem cut_rays (hf : Flux.Test f P) (hr : 0 < r) (ha : 0 < a)
    (hi : IntegrableOn (chopped f r a) (Ioi 0))
    (hj : IntegrableOn (chopped (flipped f) (-r) a) (Ioi 0)) :
    endpoint (innerCut f a) r =
      (∫ s in Ioi (0:ℝ), chopped f r a s) +
      (∫ s in Ioi (0:ℝ), chopped (flipped f) (-r) a s) := by
  have ht : Tendsto (fun b => b+r) atTop atTop := tendsto_atTop_add_const_right atTop r tendsto_id
  have hu : Tendsto (fun b => b-r) atTop atTop := by
    simpa only [sub_eq_add_neg,id_eq] using tendsto_atTop_add_const_right atTop (-r) tendsto_id
  apply tendsto_nhds_unique (endpoint_large hf ha hr)
  refine ((intervalIntegral_tendsto_integral_Ioi 0 hi ht).add
    (intervalIntegral_tendsto_integral_Ioi 0 hj hu)).congr' ?_
  filter_upwards [eventually_ge_atTop (0:ℝ)] with b hb
  exact (window_halves hf.cont ha hr hb).symm

theorem bridge (hf : Flux.Test f P) (hr : 0 < r)
    (hp : IsPV (raw f r) r y) (hn : IsPV (raw (flipped f) (-r)) (-r) z) :
    endpoint (transform f) r = y+z := by
  have hc : Continuous (flipped f) := (hf.cont.comp continuous_neg).neg
  obtain ⟨hi,ht⟩ := chopped_limit hf.cont hp
  obtain ⟨hj,hu⟩ := chopped_limit hc hn
  apply tendsto_nhds_unique (endpoint_small hf hr)
  refine (ht.add hu).congr' ?_
  filter_upwards [self_mem_nhdsWithin,hi,hj] with a ha hi' hj'
  exact (cut_rays hf hr ha hi' hj').symm

end DeGregorio.Moment

module
public import DeGregorio.HardyPole

/-! # Finite parts and arbitrary inner truncations -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Hardy
open Fisher

variable {f : ℝ → ℝ} {a B : ℝ}

theorem finite_bound (hf : SmoothDatum f) (hp : Flux.Profile f B) (hz : f 0 = 0) :
    |Moment.finite f| ≤ |deriv f 0| * (1+|log (start f B)|) +
      ∫ t in Ioi (start f B), weight f t := by
  by_cases hs : deriv f 0 = 0
  · simpa only [Moment.finite,Moment.residual,hz,hs,abs_zero,start,zero_div,zero_mul,
      sub_zero,zero_add] using! (signed_tail f 0)
  have hd : 0 < start f B := div_pos (abs_pos.mpr hs) hp.pos
  apply le_of_tendsto (Moment.finite_limit hf hz).abs
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds hd)]
    with t ht ht'
  exact subtracted hf hp hz ht ht'

theorem cutoff (hf : SmoothDatum f) (hp : Flux.Profile f B) (hz : f 0 = 0)
    (ha : 0 ≤ a) (hd : a ≤ start f B) (he : a = 0 → deriv f 0 = 0) :
    IntegrableOn (weight f) (Ioi a) ∧
      (∫ t in Ioi a, weight f t) ≤ |deriv f 0| * (1+|log (start f B)|+|log a|) +
        ∫ t in Ioi (start f B), weight f t := by
  have hi := (ray hf hp hz).1
  rcases ha.eq_or_lt with h|ha'
  · have hs := he h.symm
    rw [show start f B = a by rw [start,hs,abs_zero,zero_div,h]] at hi ⊢
    exact ⟨hi,le_add_of_nonneg_left (by positivity)⟩
  have hj := weight_int hf ha'
  refine ⟨hj,?_⟩
  rw [(join_Ioi hd ((intervalIntegrable_iff_integrableOn_Ioc_of_le hd).mpr
    (hj.mono_set Ioc_subset_Ioi_self)) hi).2]
  exact add_le_add_left ((near hf hp hz ha' hd).trans
    (mul_le_mul_of_nonneg_left (by linarith [le_abs_self (log (start f B)),neg_le_abs (log a)])
      (abs_nonneg _))) _

theorem both (hf : SmoothDatum f) (hp : Flux.Profile f B) (hz : f 0 = 0)
    (ha : 0 ≤ a) (hd : a ≤ start f B) (he : a = 0 → deriv f 0 = 0) :
    IntegrableOn (weight f) (Ioi a) ∧
    max |Moment.finite f| (∫ t in Ioi a, weight f t) ≤ (∫ t in (0:ℝ)..π, capped f B t)
      + |deriv f 0| * (5+|log (start f B)|+|log a|) + mass f := by
  obtain ⟨hi,hu⟩ := cutoff hf hp hz ha hd he
  refine ⟨hi,max_le ?_ ?_⟩
  · linarith only [finite_bound hf hp hz,(ray hf hp hz).2,
      mul_nonneg (abs_nonneg (deriv f 0)) (abs_nonneg (log a))]
  · linarith only [hu,(ray hf hp hz).2]

end DeGregorio.Hardy

module
public import DeGregorio.CenterMajorant

/-! # Continuity of the signed interaction at a moving zero -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Crossing
open Moment

variable {w u X : Field} {T c z t : ℝ} (h : RegularFlow w u X T) (hz : w 0 z = 0)

include h

theorem through_cont (z r : ℝ) :
    Continuous (fun t => through opp (w t) (X t z) r) := by
  have hw : Continuous (Function.uncurry w) := h.final.hw.continuous
  have hx : Continuous (fun t => X t z) := (h.final.smooth.time z).continuous
  have hg : Continuous (Function.uncurry (fun t x => opp (w t x) (w t (x+r)))) :=
    opp_cont.comp (hw.prodMk (hw.comp
      (continuous_fst.prodMk (continuous_snd.add continuous_const))))
  exact (Flux.integral_joints hg (hx.sub continuous_const) hx).div_const _

include hz

theorem central_cont :
    ContinuousOn (fun t => central (w t) (X t z)) (Icc 0 T) := by
  have hw := h.final.hw
  have pw := h.final.pw
  obtain ⟨M,_,hm⟩ := Flux.strip_sup hw pw 0 T
  obtain ⟨D,hd,hD⟩ := Flux.strip_sup hw.space_smooth pw.space 0 T
  have hz' t (ht : t ∈ Icc 0 T) := ((h.shrink ht).zero_iff _).mpr hz
  have hi := majorant_int (D^2) (M^2)
  refine continuousOn_of_dominated (F:=fun t => through opp (w t) (X t z))
    (fun t ht => (through_integral (opp_int (h.shrink ht).profile_final
      (hz' t ht))).1.aestronglyMeasurable) ?_ hi ?_
  · intro t ht
    have hh := Icc_subset_uIcc ht
    have hl := Flux.lip_of_deriv ((hw.space t).differentiable (by simp)) (hD t hh)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact opp_cost hl hd (hm t hh) (hz' _ ht) hr
  exact Eventually.of_forall fun r => (through_cont h z r).continuousOn

end DeGregorio.Crossing

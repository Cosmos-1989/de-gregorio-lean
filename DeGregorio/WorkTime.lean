module
public import DeGregorio.CentralTime

/-! # Continuity of the full moment rate without differentiating its singular kernel -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Crossing
open Moment Flow

variable {w u X : Field} {T c z t : ℝ} (h : RegularFlow w u X T) (hz : w 0 z = 0)

def flux (f u : ℝ → ℝ) (z : ℝ) := 2*deriv f z*deriv u z

include h

theorem value_cont (z : ℝ) : Continuous (fun t => value (w t) (X t z)) :=
  (finite_cont (moving_smooth h.final.hw h.final.smooth 1 z)
    (moving_periodic h.final.pw right X z)).add
  (finite_cont (moving_smooth h.final.hw h.final.smooth (-1) z)
    (moving_periodic h.final.pw left X z))

theorem flux_cont (z : ℝ) : Continuous (fun t => flux (w t) (u t) (X t z)) :=
  (continuous_const.mul (h.final.hw.space_smooth.along h.final.smooth z)).mul
    (h.final.hu.space_smooth.along h.final.smooth z)

include hz

theorem work_cont :
    ContinuousOn (fun t => Crossing.work (w t) (u t) (X t z)) (Icc 0 T) := by
  have hp := moving_smooth h.final.hw h.final.smooth 1 z
  have hq := moving_smooth h.final.hw h.final.smooth (-1) z
  have pp := moving_periodic h.final.pw right X z
  have pq := moving_periodic h.final.pw left X z
  have hc := (finite_cont hp.time_smooth pp.time).add (finite_cont hq.time_smooth pq.time)
  refine (hc.sub (flux_cont h z)).continuousOn.congr ?_
  intro t ht
  have he := value_deriv (h.holds t ht) (((h.shrink ht).zero_iff z).mpr hz)
  have hg := ((finite_deriv hp pp t).fun_add (finite_deriv hq pq t)).unique he
  exact (eq_sub_iff_add_eq.mpr (by rw [Pi.add_apply,hg]; exact add_comm _ _))

end DeGregorio.Crossing

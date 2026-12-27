module
public import DeGregorio.PrimitiveTail
public import DeGregorio.CompactTransform

/-!
# Cancellation at infinity on the periodic lift

The difference of the two translates has a periodic primitive.
Its bound controls every tail and is independent of the center.
-/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio

namespace Line
def diffPair (f : ℝ → ℝ) (x t : ℝ) := f (x-t) - f (x+t)
def accumulated (f : ℝ → ℝ) (x b : ℝ) := ∫ t in (0:ℝ)..b, diffPair f x t
def tailCost (P : ℝ) := 2 * (2 * P * (2*π))
end Line

open Line
namespace Flux.Test
variable {f : ℝ → ℝ} {P : ℝ} (h : Test f P)
include h

theorem regular : Regular f P := ⟨h.cont,h.nonneg,h.lip⟩

theorem pair_cont (x : ℝ) : Continuous (diffPair f x) := by
  have hf := h.cont
  unfold diffPair
  fun_prop

theorem pair_deriv (x b : ℝ) : HasDerivAt (accumulated f x) (diffPair f x b) b :=
  intervalIntegral.integral_hasDerivAt_right ((h.pair_cont x).intervalIntegrable 0 b)
    ((h.pair_cont x).stronglyMeasurableAtFilter _ _) (h.pair_cont x).continuousAt

theorem pair_periodic (x : ℝ) : Function.Periodic (accumulated f x) (2*π) := by
  intro b
  have hl : Continuous (fun t => f (x-t)) := h.cont.comp (continuous_const.sub continuous_id)
  have hr : Continuous (fun t => f (x+t)) := h.cont.comp (continuous_const.add continuous_id)
  have he : (∫ t in b..b+2*π, diffPair f x t) = 0 := by
    unfold diffPair
    rw [intervalIntegral.integral_sub (hl.intervalIntegrable _ _)
      (hr.intervalIntegrable _ _),intervalIntegral.integral_comp_sub_left,
      intervalIntegral.integral_comp_add_left,sub_eq_zero]
    have hi := h.periodic.intervalIntegral_add_eq (x-(b+2*π)) (x+b)
    rwa [show x-(b+2*π)+2*π = x-b by ring,add_assoc x b] at hi
  rw [accumulated,accumulated,← intervalIntegral.integral_add_adjacent_intervals
    ((h.pair_cont x).intervalIntegrable 0 b) ((h.pair_cont x).intervalIntegrable b _),he,
    add_zero]

theorem accumulated_of_bound {W : ℝ} (hw : ∀ u, |f u| ≤ W) (x b : ℝ) :
    |accumulated f x b| ≤ 2*W*(2*π) := by
  obtain ⟨n,hn,_⟩ := existsUnique_sub_zsmul_mem_Ico two_pi_pos b 0
  rw [zero_add] at hn
  rw [← (h.pair_periodic x).sub_zsmul_eq n,accumulated,← norm_eq_abs]
  have hl : 0 ≤ 2*W := mul_nonneg two_pos.le ((abs_nonneg _).trans (hw x))
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 2*W)
    (fun t _ => ?_)).trans (mul_le_mul_of_nonneg_left ?_ hl)
  · rw [norm_eq_abs,diffPair,two_mul]
    exact (abs_sub _ _).trans (add_le_add (hw _) (hw _))
  rw [sub_zero,abs_of_nonneg hn.1]
  exact hn.2.le

theorem accumulated_bound (x b : ℝ) : |accumulated f x b| ≤ 2*P*(2*π) :=
  h.accumulated_of_bound h.bound x b

theorem band_of_bound {W : ℝ} (hw : ∀ u, |f u| ≤ W) (x : ℝ) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) :
    |band f b x - band f a x| ≤ tailCost W / a := by
  rw [band,band,← intervalIntegral.integral_add_adjacent_intervals
    (h.regular.delta_int x 0 a) (h.regular.delta_int x a b),add_sub_cancel_left]
  exact primitive_tail (h.pair_cont x) (h.pair_deriv x) (h.accumulated_of_bound hw x) ha hab

theorem band_tail (x : ℝ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    |band f b x - band f a x| ≤ tailCost P / a :=
  h.band_of_bound h.bound x ha hab

theorem transform_limit (x : ℝ) :
    Tendsto (fun b => band f b x) atTop (𝓝 (transform f x)) := by
  apply tendsto_nhds_limUnder
  apply cauchy_map_iff_exists_tendsto.mp
  apply Metric.cauchySeq_iff'.mpr
  intro ε hε
  have ht : Tendsto (fun a : ℝ => tailCost P/a) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  obtain ⟨a,ha,hh⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (ht.eventually (gt_mem_nhds hε))).exists
  exact ⟨a,fun b hb => by rw [Real.dist_eq]; exact (h.band_tail x ha hb).trans_lt hh⟩

theorem approx_of_bound {W : ℝ} (hw : ∀ u, |f u| ≤ W) (x : ℝ) {a : ℝ} (ha : 0 < a) :
    |transform f x - band f a x| ≤ tailCost W / a := by
  refine le_of_tendsto (((h.transform_limit x).sub_const (band f a x)).abs) ?_
  filter_upwards [eventually_ge_atTop a] with b hb
  exact h.band_of_bound hw x ha hb

theorem approximation (x : ℝ) {a : ℝ} (ha : 0 < a) :
    |transform f x - band f a x| ≤ tailCost P / a :=
  h.approx_of_bound h.bound x ha

end Flux.Test
end DeGregorio

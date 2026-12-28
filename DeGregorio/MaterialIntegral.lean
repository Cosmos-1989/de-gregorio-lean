module
public import DeGregorio.ArmPart

/-! # Differentiation on a closed time interval with an open spatial endpoint -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Local
open Fisher


/-- A transported difference may have no prescribed value at the end of the ray. -/
structure Variation (F D : Field) (T L C : ℝ) : Prop where
  size : 0 < L
  initial : ∀ r ∈ Ioc 0 L, F 0 r = 0
  space : ∀ t ∈ Icc 0 T, ContinuousOn (F t) (Ioc 0 L)
  rate : ∀ t ∈ Icc 0 T, ContinuousOn (D t) (Ioc 0 L)
  time : ∀ r ∈ Ioc 0 L, ContinuousOn (fun s => D s r) (Icc 0 T)
  bound : ∀ t ∈ Icc 0 T, ∀ r ∈ Ioc 0 L, ‖D t r‖ ≤ C
  law : ∀ t ∈ Icc 0 T, ∀ r ∈ Ioc 0 L,
    HasDerivWithinAt (fun s => F s r) (D t r) (Icc 0 T) t

namespace Variation
variable {F D : Field} {T L C t s : ℝ} (h : Variation F D T L C)
include h

theorem change (ht : t ∈ Icc 0 T) (hs : s ∈ Icc 0 T) {r : ℝ} (hr : r ∈ Ioc 0 L) :
    ‖F s r - F t r‖ ≤ C * ‖s-t‖ :=
  (convex_Icc (0:ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f:=fun x => F x r) (f':=fun x => D x r)
    (fun x hx => h.law x hx r hr) (fun x hx => h.bound x hx r hr) ht hs

theorem finite (ht : t ∈ Icc 0 T) : IntegrableOn (F t) (Ioc 0 L) := by
  refine (integrableOn_const (C:=C*‖t‖) measure_Ioc_lt_top.ne).integrable.mono'
    ((h.space t ht).aestronglyMeasurable measurableSet_Ioc) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  simpa only [h.initial r hr,sub_zero] using
    h.change (left_mem_Icc.mpr (ht.1.trans ht.2)) ht hr

theorem cont :
    ContinuousOn (fun t => ∫ r in Ioc 0 L, D t r) (Icc 0 T) := by
  refine continuousOn_of_dominated (F:=D) (bound:=fun _ => C)
    (fun s hs => (h.rate s hs).aestronglyMeasurable measurableSet_Ioc) ?_
    (integrableOn_const measure_Ioc_lt_top.ne) ?_
  · intro s hs
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact h.bound s hs r hr
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  exact h.time r hr

theorem derivative (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun s => ∫ r in Ioc 0 L, F s r)
      (∫ r in Ioc 0 L, D t r) (Icc 0 T) t := by
  let Q := fun s r => (F s r - F t r)/(s-t)
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have ht' : Tendsto (fun s => ∫ r in Ioc 0 L, Q s r) (𝓝[Icc 0 T \ {t}] t)
      (𝓝 (∫ r in Ioc 0 L, D t r)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => C) ?_ ?_
      (integrableOn_const measure_Ioc_lt_top.ne) ?_
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact (((h.finite hs.1).sub (h.finite ht)).div_const _).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with s hs
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      have hn : s ≠ t := hs.2
      dsimp only [Q]
      rw [norm_div,div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hn))]
      exact h.change ht hs.1 hr
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    simpa only [Q,funext (slope_def_field (fun s => F s r) t)] using
      hasDerivWithinAt_iff_tendsto_slope.mp (h.law t ht r hr)
  apply ht'.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [slope_def_field]
  exact (integral_div _ _).trans (congrArg (· / (s-t))
    (integral_sub (h.finite hs.1) (h.finite ht)))

end Variation
end DeGregorio.Local

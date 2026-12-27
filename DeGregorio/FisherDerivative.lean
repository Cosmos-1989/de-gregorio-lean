module
public import DeGregorio.BulkTime

/-!
# Differentiating the full finite part

In label coordinates only the root weights remain in the series.
The volume integral has a continuous integrand even on a zero set of
positive measure.
-/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio
open Fisher Flow

namespace Fisher
def rate (f q : ℝ → ℝ) (c : ℝ) := source f q + 2*rootSum f c q
def total (w X : Field) (c t : ℝ) := information (w t) (X t c)
def increment (w u X : Field) (c t : ℝ) :=
  ((∫ s in (0:ℝ)..t, source (w s) (dx u s)) +
    2*rootSum (w 0) c (primitive (Flow.trace X (dx u)) t)) + information (w 0) c

end Fisher

namespace RegularFlow
variable {w u X : Field} {T c t : ℝ} (h : RegularFlow w u X T)
include h

theorem fisher_change (hc : w 0 c = 0) : total w X c T = increment w u X c T := by
  have he := h.information_change hc
  have hj : logJac X T = primitive (Flow.trace X (dx u)) T := by
    funext x
    rw [logJac,h.jac_exp,log_exp]
    rfl
  rw [h.bulk_total,hj] at he
  exact sub_eq_iff_eq_add.mp he

theorem rate_material (c : ℝ) : rate (w T) (dx u T) (X T c) =
    source (w T) (dx u T) + 2*rootSum (w 0) c (Flow.trace X (dx u) T) := by
  rw [rate,h.rootSum_transport (h.final.hu.space_smooth.space T).continuous]
  rfl

theorem increment_deriv (c : ℝ) :
    HasDerivAt (increment w u X c) (rate (w T) (dx u T) (X T c)) T := by
  have hi := source_cont h.final.hw h.final.hu
  have he := intervalIntegral.integral_hasDerivAt_right (hi.intervalIntegrable 0 T)
    (hi.stronglyMeasurableAtFilter _ _) hi.continuousAt
  have hs := root_primitive h.profile_initial
    (h.final.hu.space_smooth.in_labels h.final.smooth) c T
  rw [h.rate_material]
  exact (he.add (hs.const_mul 2)).add_const _

theorem fisher_derivWithin (hc : w 0 c = 0) (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (total w X c) (rate (w t) (dx u t) (X t c)) (Icc 0 T) t :=
  ((h.shrink ht).increment_deriv c).hasDerivWithinAt.congr
    (fun _ hs => (h.shrink hs).fisher_change hc) ((h.shrink ht).fisher_change hc)

theorem fisher_deriv (hc : w 0 c = 0) (ht : t ∈ Ioo 0 T) :
    HasDerivAt (total w X c) (rate (w t) (dx u t) (X t c)) t :=
  (h.fisher_derivWithin hc (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)

theorem total_cont (hc : w 0 c = 0) : ContinuousOn (total w X c) (Icc 0 T) :=
  fun _ ht => (h.fisher_derivWithin hc ht).continuousWithinAt

theorem rate_cont (c : ℝ) :
    ContinuousOn (fun t => rate (w t) (dx u t) (X t c)) (Icc 0 T) := by
  have hs := root_continuous h.profile_initial
    (h.final.hu.space_smooth.in_labels h.final.smooth) c
  exact ((source_cont h.final.hw h.final.hu).add (hs.const_mul 2)).continuousOn.congr
    (fun t ht => (h.shrink ht).rate_material c)

end RegularFlow
end DeGregorio

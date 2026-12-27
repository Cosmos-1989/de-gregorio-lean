module
public import DeGregorio.FisherChange
public import DeGregorio.RootTime

/-! # Returning the Schwarzian term to physical space -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory
namespace DeGregorio
open Flow Fisher

namespace Fisher
def source (f q : ℝ → ℝ) :=
  -2 * ∫ x in (0:ℝ)..2*π, |f x| * deriv (deriv q) x

def sourceLabels (w u X : Field) (t x : ℝ) :=
  -2*(|w 0 x| * (dx X t x^2 * dx (dx (dx u)) t (X t x)))

theorem source_cont {w u : Field} (hw : Smooth w) (hu : Smooth u) :
    Continuous (fun t => source (w t) (dx u t)) :=
  (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun t x => |w t x| * dx (dx (dx u)) t x)
    ((ContDiff.continuous hw).abs.mul
      (ContDiff.continuous hu.space_smooth.space_smooth.space_smooth)) 0 (2*π)).const_mul (-2)

end Fisher

namespace RegularFlow
variable {w u X : Field} {T : ℝ} (h : RegularFlow w u X T)
include h

theorem sourceLabels_cont : Continuous (Function.uncurry (sourceLabels w u X)) := by
  have hv := ContDiff.continuous
    (h.final.hu.space_smooth.space_smooth.space_smooth.in_labels h.final.smooth)
  have hj := ContDiff.continuous h.final.smooth.space_smooth
  exact (((h.profile_initial.1.continuous.comp continuous_snd).abs.mul
    ((hj.pow 2).mul hv))).const_mul (-2)

theorem bulk_primitive (x : ℝ) :
    bulk w X T x = ∫ t in (0:ℝ)..T, sourceLabels w u X t x := by
  have hc : Continuous (fun t => sourceLabels w u X t x) :=
    h.sourceLabels_cont.comp (continuous_id.prodMk continuous_const)
  have hd : ∀ t ∈ uIcc 0 T, HasDerivAt (fun s => bulk w X s x) (sourceLabels w u X t x) t := by
    rw [uIcc_of_le h.time]
    intro t ht
    exact (((h.shrink ht).schwarz_rate x).const_mul |w 0 x|).const_mul (-2)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)]
  simp [bulk,h.initial_schwarz]

theorem source_substitution (c : ℝ) :
    (∫ x in c..(c+2*π), sourceLabels w u X T x) = source (w T) (dx u T) := by
  let g := fun y => |w T y| * dx (dx (dx u)) T y
  have hp : Function.Periodic g (2*π) := by
    intro y
    unfold g
    rw [h.final.pw T,h.final.pu.space.space.space T]
  have hi := hp.intervalIntegral_add_eq (X T c) 0
  rw [zero_add] at hi
  change _ = -2 * ∫ y in (0:ℝ)..2*π, g y
  rw [← hi,← h.lift,← h.substitute,← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr ?_
  intro x _
  dsimp only [sourceLabels,g]
  rw [h.advect,abs_mul,abs_of_pos (h.jac_pos x)]
  ring

theorem bulk_total (c : ℝ) :
    (∫ x in c..(c+2*π), bulk w X T x) =
      ∫ s in (0:ℝ)..T, source (w s) (dx u s) := by
  simp_rw [h.bulk_primitive]
  rw [← rectangle_swap h.sourceLabels_cont]
  refine intervalIntegral.integral_congr ?_
  rw [uIcc_of_le h.time]
  exact fun t ht => (h.shrink ht).source_substitution c

end RegularFlow
end DeGregorio

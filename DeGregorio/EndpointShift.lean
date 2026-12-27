module
public import DeGregorio.Interior
public import DeGregorio.RayDensities

/-!
# Changing from the left to the right endpoint of the ordered pair

The change is a translation for each fixed separation. Applying
periodicity also to the absolute value proves integrability before
we integrate in the new outer variable.
-/

@[expose] public section
noncomputable section
open Real Set MeasureTheory
namespace DeGregorio.Flux

def shiftedDensity (f Q : ℝ → ℝ) (y r : ℝ) := density f Q (y-r) r

theorem bracket_periodic {Q : ℝ → ℝ} (hp : Function.Periodic Q (2*π)) (r : ℝ) :
    Function.Periodic (fun x => bracket Q x r) (2*π) := by
  intro x
  have he := intervalIntegral.integral_comp_add_right (a := x) (b := x+r) Q (2*π)
  simp only [hp _] at he
  dsimp only
  rw [bracket,bracket,add_right_comm x (2*π) r,hp,hp,← he]

theorem density_periodic {f Q : ℝ → ℝ} (hf : Function.Periodic f (2*π))
    (hq : Function.Periodic Q (2*π)) (r : ℝ) :
    Function.Periodic (fun x => density f Q x r) (2*π) := by
  intro x
  dsimp only [density,pair]
  rw [show bracket Q (x+2*π) r = bracket Q x r from bracket_periodic hq r x,
    add_right_comm x (2*π) r,hf,hf]

theorem translate_period {f : ℝ → ℝ} (hp : Function.Periodic f (2*π)) (r : ℝ) :
    (∫ y, f (y-r) ∂periodMeasure) = ∫ x, f x ∂periodMeasure := by
  simp only [periodMeasure,← intervalIntegral.integral_of_le two_pi_pos.le]
  rw [intervalIntegral.integral_comp_sub_right]
  simpa only [zero_add,zero_sub,show -r+2*π = 2*π-r by ring] using
    hp.intervalIntegral_add_eq (-r) 0

namespace Profile
variable {f Q : ℝ → ℝ} {B P : ℝ} (h : Profile f B) (hq : Half Q P)
    (hp : Function.Periodic Q (2*π))
include h hq hp

theorem shifted_product :
    Integrable (Function.uncurry (shiftedDensity f Q)) (periodMeasure.prod Ray.ray) := by
  have hm : Measurable (Function.uncurry (shiftedDensity f Q)) :=
    (density_meas h.diff.continuous hq.cont).comp
      ((measurable_fst.sub measurable_snd).prodMk measurable_snd)
  refine (integrable_prod_iff' hm.aestronglyMeasurable).mpr ⟨?_,?_⟩
  · filter_upwards with r
    have hc : Continuous (fun y => density f Q (y-r) r) :=
      (density_cont h.diff.continuous hq.cont r).comp (continuous_id.sub continuous_const)
    exact hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  refine (h.absolute hq).integrable.congr (Filter.Eventually.of_forall fun r => ?_)
  exact (translate_period (f := fun x => ‖density f Q x r‖)
    (fun x => congrArg norm (density_periodic h.periodic hp r x)) r).symm

theorem right_endpoint :
    (∫ y, ∫ r, shiftedDensity f Q y r ∂Ray.ray ∂periodMeasure) = interior f Q 0 := by
  rw [integral_integral_swap (h.shifted_product hq hp)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun r =>
    translate_period (density_periodic h.periodic hp r) r)

end Profile
end DeGregorio.Flux

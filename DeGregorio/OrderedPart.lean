module
public import DeGregorio.PairMass

/-!
# The ordered finite part

The truncated integral in the order used in the paper is a genuine
iterated integral. Absolute integrability at every positive cutoff
permits integration first over a period and then over the separation.
-/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff
namespace DeGregorio.Flux

def ordered (f : ℝ → ℝ) (a : ℝ) :=
  ∫ x in (0 : ℝ)..2*π, max (f x) 0 * ∫ r in Ioi a, max (-f (x+r)) 0 / r^4

def energy (f : ℝ → ℝ) := logPart (mass f) (logCoeff f)

abbrev periodMeasure : Measure ℝ := volume.restrict (Ioc (0 : ℝ) (2*π))

theorem cutoff_integrable {F : ℝ → ℝ → ℝ} {M a : ℝ} (ha : 0 < a)
    (hc : Continuous (Function.uncurry F)) (hb : ∀ x r, |F x r| ≤ M) :
    Integrable (Function.uncurry fun x r => F x r / r^4)
      (periodMeasure.prod (volume.restrict (Ioi a))) := by
  have hi : Integrable (fun _ : ℝ => (1 : ℝ)) periodMeasure := integrable_const _
  have hh := hi.mul_prod (fourth_integrable ha).integrable
  simp only [one_mul] at hh
  simp only [div_eq_mul_inv]
  exact hh.bdd_mul hc.aestronglyMeasurable (Eventually.of_forall
    (fun z => by rw [norm_eq_abs]; exact hb z.1 z.2))

namespace Profile
variable {f : ℝ → ℝ} {B : ℝ} (h : Profile f B)
include h

theorem pair_integrable {a : ℝ} (ha : 0 < a) :
    Integrable (Function.uncurry fun x r => pair f r x / r^4)
      (periodMeasure.prod (volume.restrict (Ioi a))) := by
  have hf := h.diff.continuous
  refine cutoff_integrable (M := supNorm f ^ 2) ha ?_ (fun x r => ?_)
  · unfold Function.uncurry pair
    fun_prop
  rw [abs_of_nonneg (pair_nonneg f r x)]
  exact pair_bound (supNorm_bound hf h.periodic) r x

theorem ordered_eq {a : ℝ} (ha : 0 < a) :
    ordered f a = ∫ r in Ioi a, mass f r / r^4 := by
  rw [ordered, intervalIntegral.integral_of_le two_pi_pos.le]
  have he (x : ℝ) : max (f x) 0 * (∫ r in Ioi a, max (-f (x+r)) 0 / r^4) =
      ∫ r in Ioi a, pair f r x / r^4 := by
    rw [← integral_const_mul]
    simp only [pair, mul_div_assoc]
  simp_rw [he]
  rw [integral_integral_swap (h.pair_integrable ha)]
  simp only [mass, intervalIntegral.integral_of_le two_pi_pos.le, periodMeasure, integral_div]

theorem energy_control {a : ℝ} (ha : a ∈ Ioc (0 : ℝ) 1) :
    |ordered f a - logCoeff f * log (1/a) - energy f| ≤ fluxCost 1 B * a := by
  rw [h.ordered_eq ha.1]
  exact h.cubic.estimate ha

theorem energy_limit : Tendsto (fun a => ordered f a - logCoeff f * log (1/a))
    (𝓝[>] 0) (𝓝 (energy f)) :=
  tendsto_linear (fun _ ha => h.energy_control ha)

end Profile

/-- The weight at a flat zero, an upward crossing, or an endpoint of
a zero interval is zero. No enumeration of the simple zeros is required. -/
theorem finite_part (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f)
    (hp : Function.Periodic f (2*π)) :
    let γ := fun a : ℝ =>
      if a ∈ Ico 0 (2*π) ∧ f a = 0 then max (-deriv f a) 0 else 0
    Summable (fun a => γ a ^ 2) ∧ ∃ E : ℝ,
      Tendsto (fun η => (∫ x in (0 : ℝ)..2*π,
        max (f x) 0 * ∫ r in Ioi η, max (-f (x+r)) 0 / r^4) -
        ((∑' a, γ a ^ 2)/6) * log (1/η)) (𝓝[>] 0) (𝓝 E) := by
  obtain ⟨B,h⟩ := profile_of_smooth (f := f) ⟨hf,hp⟩
  exact ⟨h.squared, energy f, h.energy_limit⟩

end DeGregorio.Flux

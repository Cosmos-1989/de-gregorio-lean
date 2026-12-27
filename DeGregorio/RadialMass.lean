module
public import DeGregorio.Interval
public import DeGregorio.RayProfile

/-!
# Two mass bounds on a ray

The constants R and B control interval masses, while P is just a
local regularity constant. P will disappear from all quantitative
estimates. Neither derivative of the density is needed.
-/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Scale

def mass (f : ℝ → ℝ) (t : ℝ) := ∫ r in (0:ℝ)..t, f r
def avg (f : ℝ → ℝ) (t : ℝ) := mass f t / t

structure Density (f : ℝ → ℝ) (R B : ℝ) : Prop where
  cont : Continuous f
  pos : ∀ r, 0 < r → 0 ≤ f r
  linear : ∃ P : ℝ, ∀ r, 0 ≤ r → |f r| ≤ P*r
  first : ∀ r, 0 < r → mass f r ≤ R*r^2
  second : ∀ r, 0 < r → mass f r ≤ B*r*√r

namespace Density
variable {f : ℝ → ℝ} {R B : ℝ} (h : Density f R B)
include h

theorem mass_deriv (x : ℝ) : HasDerivAt (mass f) (f x) x :=
  intervalIntegral.integral_hasDerivAt_right (h.cont.intervalIntegrable 0 x)
    (h.cont.stronglyMeasurableAtFilter _ _) h.cont.continuousAt

theorem mass_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ mass f x := by
  rw [mass,intervalIntegral.integral_of_le hx]
  exact setIntegral_nonneg measurableSet_Ioc fun r hr => h.pos r hr.1

theorem R_nonneg : 0 ≤ R := by
  simpa using (h.mass_nonneg zero_le_one).trans (h.first 1 zero_lt_one)

theorem B_nonneg : 0 ≤ B := by
  simpa using (h.mass_nonneg zero_le_one).trans (h.second 1 zero_lt_one)

theorem avg_deriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt (avg f) (f x / x - mass f x / x^2) x := by
  refine ((h.mass_deriv x).fun_div (hasDerivAt_id' x) hx.ne').congr_deriv ?_
  field_simp

theorem avg_first {x : ℝ} (hx : 0 ≤ x) : avg f x ≤ R*x := by
  rcases hx.eq_or_lt with rfl | hp
  · simp [avg]
  rw [avg,div_le_iff₀ hp]
  exact (h.first x hp).trans_eq (by ring)

theorem avg_second {x : ℝ} (hx : 0 < x) : avg f x ≤ B*√x := by
  rw [avg,div_le_iff₀ hx]
  exact (h.second x hx).trans_eq (by ring)

theorem avg_cont (b : ℝ) : ContinuousOn (avg f) (Icc 0 b) := by
  intro t ht
  rcases ht.1.eq_or_lt with he|hp
  · subst t
    rw [ContinuousWithinAt,show avg f 0 = 0 by simp [avg]]
    have hu : Tendsto (fun t => R*t) (𝓝[Icc 0 b] 0) (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_const_nhds (x := R)).mul
        (show Tendsto (fun t => t) (𝓝[Icc 0 b] 0) (𝓝 0) from nhdsWithin_le_nhds)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact div_nonneg (h.mass_nonneg hx.1) hx.1
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact h.avg_first hx.1
  exact (h.avg_deriv hp).continuousAt.continuousWithinAt

theorem quotient_int (b : ℝ) : IntegrableOn (fun x => f x / x) (Icc 0 b) := by
  obtain ⟨P,hp⟩ := h.linear
  have hi : IntegrableOn (fun _ : ℝ => P) (Icc 0 b) := continuous_const.integrableOn_Icc
  refine hi.mono' ((h.cont.measurable.div measurable_id).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  rw [norm_eq_abs,abs_div,abs_of_nonneg hx.1]
  rcases hx.1.eq_or_lt with he|hu
  · subst x
    simpa using (abs_nonneg _).trans (hp 1 zero_le_one)
  exact (div_le_iff₀ hu).mpr (hp _ hu.le)

end Density
end DeGregorio.Scale

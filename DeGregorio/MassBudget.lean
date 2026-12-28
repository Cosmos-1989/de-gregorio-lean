module
public import DeGregorio.TrueBudget
public import DeGregorio.MovingDissipation

/-! # Actual dissipation and mass on a regular interval -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Material

def energy (w : Field) (t : ℝ) :=
  1 + (Ray.dissipation (w t)).toReal + Fisher.mass (w t)^3

theorem energy_one (w : Field) (t : ℝ) : 1 ≤ energy w t := by
  have hh := Fisher.mass_ge (w t)
  exact le_trans (le_add_of_nonneg_right ENNReal.toReal_nonneg)
    (le_add_of_nonneg_right (pow_nonneg (zero_le_one.trans hh) _))

variable {w u X : Field} {T U R : ℝ}
theorem energy_controllable (h : RegularFlow w u X T) :
    IntervalIntegrable (energy w) volume 0 T ∧
    (∫ t in (0:ℝ)..T, energy w t) ≤
      2 * (∫ t in (0:ℝ)..T, cost w u t) + ∫ t in (0:ℝ)..T, Fisher.mass (w t)^3 := by
  let D := fun t => 1 + (Ray.dissipation (w t)).toReal
  have hd : Measurable D :=
    measurable_const.add (Ray.measurable_dissipation (ContDiff.continuous h.final.hw)).ennreal_toReal
  have ht := h.time
  have hc := ((cost_cont h).intervalIntegrable_of_Icc (μ:=volume) ht).const_mul 2
  have hD : IntervalIntegrable D volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
    refine hc.1.integrable.mono' hd.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t hs
    rw [norm_eq_abs,abs_of_nonneg (show 0 ≤ D t by unfold D; positivity)]
    exact (cost_bounds h (Ioc_subset_Icc_self hs)).1
  have hm : IntervalIntegrable (fun t => Fisher.mass (w t)^3) volume 0 T :=
    ((Fisher.mass_cont h.final.hw).pow 3).intervalIntegrable _ _
  refine ⟨hD.add hm,?_⟩
  have hv := intervalIntegral.integral_mono_on ht hD hc
    (fun _ hs => (cost_bounds h hs).1)
  rw [intervalIntegral.integral_const_mul] at hv
  unfold energy
  rw [intervalIntegral.integral_add hD hm]
  exact add_le_add_left hv _

namespace Plan

def limit {f : ℝ → ℝ} (p : Plan f U) :=
  max p.threshold (max p.massPrice (4*(p.G+1)*p.price))

variable (p : Plan (w 0) U) (h : Stage w u X T U R)

theorem large {f : ℝ → ℝ} (p : Plan f U) : 1024 ≤ p.limit :=
  p.threshold_ge.trans (le_max_left _ _)

include h
theorem bounds (hr : p.limit ≤ R) :
    (∀ t ∈ Icc 0 T, Fisher.mass (w t)^2 ≤ p.limit*size R) ∧
    IntervalIntegrable (energy w) volume 0 T ∧
    (∫ t in (0:ℝ)..T, energy w t) ≤ p.limit*size R := by
  have h₀ : p.threshold ≤ R := (le_max_left _ _).trans hr
  have h₁ : 1 ≤ R := by linarith only [hr,p.large]
  have hv := zero_le_one.trans (size_one h₁)
  obtain ⟨hi,he⟩ := energy_controllable h.flow
  refine ⟨fun t ht => (p.pointwise h h₀ t ht).trans
    (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hv),hi,?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (show 4*(p.G+1)*p.price ≤ p.limit from (le_max_right _ _).trans (le_max_right _ _)) hv)
  linarith only [he,p.production h h₀,p.integrated_mass h h₀]

end Plan
end DeGregorio.Material

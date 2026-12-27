module
public import DeGregorio.EndpointShift
public import DeGregorio.IntegratedCost
public import DeGregorio.SourceSigns

/-! # The two directions of the ordered dissipation -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal
namespace DeGregorio.Flux
open Line

def fromLeft (f : ℝ → ℝ) :=
  ∫⁻ y, ENNReal.ofReal (max (-f y) 0) * Ray.D (Ray.incoming f y) ∂periodMeasure

def fromRight (f : ℝ → ℝ) :=
  ∫⁻ x, ENNReal.ofReal (max (f x) 0) * Ray.D (Ray.outgoing f x) ∂periodMeasure

theorem strict_gap {F : ℝ → ℝ} (hc : Continuous F) (hh : F 0 < 0) :
    ∃ d : ℝ, 0 < d ∧ ∀ s, |s| ≤ d → max (F s) 0 = 0 := by
  obtain ⟨d,hd,he⟩ := Metric.eventually_nhds_iff.mp
    (hc.continuousAt.eventually (gt_mem_nhds hh))
  refine ⟨d/2,half_pos hd,fun s hs => max_eq_right (le_of_lt (he ?_))⟩
  rw [Real.dist_eq,sub_zero]
  exact hs.trans_lt (half_lt_self hd)

theorem left_action (f : ℝ → ℝ) (y : ℝ) :
    action (positivePart f) y (negativePart f y) =
      shiftedDensity f (periodicH (positivePart f)) y := by
  funext r
  rw [action,shiftedDensity,density,pair,sub_add_cancel]
  change max (-f y) 0 * (_ / r^4 * max (f (y-r)) 0) = _
  ring

namespace Test
variable {f : ℝ → ℝ} {P B : ℝ} (h : Test f P)
include h

theorem right_action (x : ℝ) :
    action (reflect (negativePart f)) (-x) (positivePart f x) =
      fun r => -density f (periodicH (negativePart f)) x r := by
  funext r
  rw [action,h.negative.reverse_bracket,reflect,show -(-x-r) = x+r by ring,density,pair]
  change max (f x) 0 * (_ / r^4 * max (-f (x+r)) 0) = _
  ring

theorem incoming_cost (p : Profile f B) :
    fromLeft f ≠ ⊤ ∧ (fromLeft f).toReal ≤ -(π * interior f (periodicH (positivePart f)) 0) := by
  have hg (y : ℝ) (hy : 0 < negativePart f y) :
      ∃ d : ℝ, 0 < d ∧ ∀ s, |s| ≤ d → positivePart f (y-s) = 0 := by
    apply strict_gap (F := fun s => f (y-s)) (h.cont.comp (continuous_const.sub continuous_id))
    rw [sub_zero]
    exact neg_pos.mp ((lt_max_iff.mp hy).resolve_right (lt_irrefl _))
  have he := p.shifted_product h.positive.periodicH_half h.positive.periodicH_periodic
  have hv := p.right_endpoint h.positive.periodicH_half h.positive.periodicH_periodic
  have hi : Integrable (Function.uncurry fun y => action (positivePart f) y (negativePart f y))
      (periodMeasure.prod Ray.ray) := by simp_rw [left_action]; exact he
  have hu := h.positive.integrated_action (Y := id) (M := negativePart f)
    (fun _ => le_max_right _ _) (fun _ => le_max_right _ _) hg hi
  simp only [id_eq,left_action,hv] at hu
  exact hu

theorem outgoing_cost (p : Profile f B) :
    fromRight f ≠ ⊤ ∧ (fromRight f).toReal ≤ π * interior f (periodicH (negativePart f)) 0 := by
  have hg (x : ℝ) (hx : 0 < positivePart f x) :
      ∃ d : ℝ, 0 < d ∧ ∀ s, |s| ≤ d → reflect (negativePart f) (-x-s) = 0 := by
    simp only [reflect,show ∀ s : ℝ, -(-x-s) = x+s by intro; ring]
    apply strict_gap (F := fun s => -f (x+s)) (h.cont.comp (continuous_const.add continuous_id)).neg
    rw [add_zero]
    exact neg_lt_zero.mpr ((lt_max_iff.mp hx).resolve_right (lt_irrefl _))
  have hi : Integrable (Function.uncurry fun x =>
      action (reflect (negativePart f)) (-x) (positivePart f x)) (periodMeasure.prod Ray.ray) := by
    simp_rw [h.right_action]
    exact (p.product h.negative.periodicH_half).neg
  have hu := h.negative.reversed.integrated_action (Y := Neg.neg) (M := positivePart f)
    (fun _ => le_max_right _ _) (fun _ => le_max_right _ _) hg hi
  have hv := p.interior_order h.negative.periodicH_half (a := 0) le_rfl
  rw [intervalIntegral.integral_of_le two_pi_pos.le] at hv
  change (∫ x, ∫ r, density f (periodicH (negativePart f)) x r ∂Ray.ray ∂periodMeasure) = _ at hv
  have he (x : ℝ) : rayCost (reflect (negativePart f)) (-x) (positivePart f x) =
      ENNReal.ofReal (max (f x) 0) * Ray.D (Ray.outgoing f x) := by
    simp only [rayCost,Ray.outgoing,reflect,negativePart,positivePart,
      show ∀ s : ℝ, -(-x-s) = x+s by intro; ring]
  simp only [he,h.right_action,integral_neg,hv,mul_neg,neg_neg] at hu
  exact hu

end Test
end DeGregorio.Flux

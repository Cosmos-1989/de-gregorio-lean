module
public import DeGregorio.BracketLimit
public import DeGregorio.BridgeIntegral
public import DeGregorio.PeriodicHilbert

/-!
# Dominating the bracket by one iterated principal value

First enlarge the source interval at fixed pole cutoff. Then remove
the cutoff for each separation. Nothing here requires a uniform gap
as the outer point varies.
-/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Flux
open Line

theorem bracket_scale (f : ℝ → ℝ) (c x r : ℝ) :
    bracket (fun t => c * f t) x r = c * bracket f x r := by
  rw [bracket,bracket,intervalIntegral.integral_const_mul]
  ring

theorem bracket_sub {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (x r : ℝ) :
    bracket (fun t => f t - g t) x r = bracket f x r - bracket g x r := by
  rw [bracket,bracket,bracket,intervalIntegral.integral_sub (hf.intervalIntegrable _ _)
    (hg.intervalIntegrable _ _)]
  ring

namespace Test
variable {f : ℝ → ℝ} {P : ℝ} (h : Test f P)
include h

theorem source_cut {y d a r : ℝ} (hf : ∀ x, 0 ≤ f x)
    (hg : ∀ s, |s| ≤ d → f (y-s) = 0)
    (ha : 0 < a) (hd : a ≤ d) (hr : 4*a ≤ r)
    (hi : IntegrableOn (fun s => f (y-s) * Ray.rawPair r s) (Ray.puncture r a)) :
    bracket (innerCut f a) (y-r) r / r^4 ≤
      ∫ s in Ray.puncture r a, f (y-s) * Ray.rawPair r s := by
  obtain ⟨hj,ht⟩ := piece_limit (φ := fun s => f (y-s)) hi
  refine le_of_tendsto_of_tendsto
    ((h.bracket_large ha (by linarith : 0 < r) y).div_const (r^4)) ht ?_
  filter_upwards [eventually_ge_atTop 0] with b hb
  exact finite_comparison h.cont hf hg hb ha hd hr hj

theorem source_comparison {y d r g : ℝ} (hf : ∀ x, 0 ≤ f x) (hd : 0 < d)
    (hg : ∀ s, |s| ≤ d → f (y-s) = 0) (hr : 0 < r)
    (hp : Ray.IsPV (fun s => f (y-s) * Ray.rawPair r s) r g) :
    bracket (periodicH f) (y-r) r / r^4 ≤ π⁻¹ * g := by
  unfold periodicH
  rw [bracket_scale,mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (inv_pos.mpr pi_pos).le
  refine le_of_tendsto_of_tendsto ((h.bracket_small hr y).div_const (r^4)) hp.2 ?_
  filter_upwards [hp.1,Ioc_mem_nhdsGT hd,Ioc_mem_nhdsGT
    (by positivity : 0 < r/4)] with a hi ha hb
  exact h.source_cut hf hg ha.1 ha.2 (by linarith [hb.2]) hi

end Test
end DeGregorio.Flux

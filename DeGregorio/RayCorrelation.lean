module
public import DeGregorio.RayProfile
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Correlations of decaying functions

Differentiating in the displacement needs a bound on the derivative
of just one entry. Reflection moves a derivative between entries.
-/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Ray

def corr (F G : ℝ → ℝ) (h : ℝ) := ∫ t, F t * G (t+h)

namespace Decay
variable {F G H : ℝ → ℝ} (f : Decay F) (g : Decay G)
include f g

theorem cross_integrable (a : ℝ) : Integrable (fun t => F t * G (t+a)) := by
  obtain ⟨K,hK⟩ := g.bounded
  have hc : Continuous (fun t => G (t+a)) := g.cont.comp (continuous_id.add continuous_const)
  have hi := f.integrable.bdd_mul (c := K) hc.aestronglyMeasurable
    (Eventually.of_forall fun t => by rw [norm_eq_abs]; exact hK _)
  simpa only [mul_comm] using hi

theorem corr_bound : ∃ K : ℝ, ∀ a, |corr F G a| ≤ K := by
  obtain ⟨K,hK⟩ := g.bounded
  refine ⟨∫ t, |F t| * K,fun a => ?_⟩
  rw [corr, ← norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans
    (integral_mono (f.cross_integrable g a).norm (f.integrable.abs.mul_const K) (fun t => ?_))
  rw [norm_eq_abs,abs_mul]
  exact mul_le_mul_of_nonneg_left (hK _) (abs_nonneg _)

theorem corr_cont : Continuous (corr F G) := by
  obtain ⟨K,hK⟩ := g.bounded
  apply continuous_iff_continuousAt.mpr
  intro a
  refine tendsto_integral_filter_of_dominated_convergence
    (F := fun h t => F t * G (t+h)) (f := fun t => F t * G (t+a))
    (fun t => |F t| * K)
    (Eventually.of_forall fun h => (f.cross_integrable g h).aestronglyMeasurable)
    (Eventually.of_forall (fun h => Eventually.of_forall fun t => ?_))
    (f.integrable.abs.mul_const K) (Eventually.of_forall fun t => ?_)
  · rw [norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_left (hK _) (abs_nonneg _)
  exact ((g.cont.comp (continuous_const.add continuous_id)).const_mul (F t)).tendsto a

theorem corr_deriv (d : Decay H) (hd : ∀ x, HasDerivAt G (H x) x) (a : ℝ) :
    HasDerivAt (corr F G) (corr F H a) a := by
  obtain ⟨K,hK⟩ := d.bounded
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun h t => F t * G (t+h)) (F' := fun h t => F t * H (t+h))
    (bound := fun t => |F t| * K) (x₀ := a) univ_mem
    (Eventually.of_forall fun h => (f.cross_integrable g h).aestronglyMeasurable)
    (f.cross_integrable g a) (f.cross_integrable d a).aestronglyMeasurable
    (Eventually.of_forall (fun t h _ => ?_)) (f.integrable.abs.mul_const K)
    (Eventually.of_forall (fun t h _ => ?_))).2
  · rw [norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_left (hK _) (abs_nonneg _)
  exact ((hd (t+h)).comp_const_add t h).const_mul (F t)

end Decay

theorem corr_symm (F G : ℝ → ℝ) (a : ℝ) : corr F G (-a) = corr G F a := by
  rw [corr, ← integral_add_right_eq_self (fun t => F t * G (t + -a)) a]
  simp only [add_neg_cancel_right,corr,mul_comm]

theorem corr_self_zero (F : ℝ → ℝ) : corr F F 0 = ∫ x, F x ^ 2 := by
  simp only [corr,add_zero,sq]

theorem shift_corr {F : ℝ → ℝ} (f : Decay F) (h : ℝ) :
    shiftEnergy F h = 2 * (corr F F 0 - corr F F h) := by
  have hi := f.square
  have hj := hi.comp_add_right h
  have hm := (f.cross_integrable f h).const_mul 2
  have hp : Integrable (fun t => F t^2 + F (t+h)^2) := hi.add hj
  have he (t : ℝ) : (F t - F (t+h))^2 =
      (F t^2 + F (t+h)^2) - 2 * (F t * F (t+h)) := by ring
  unfold shiftEnergy
  simp_rw [he]
  rw [integral_sub hp hm, integral_add hi hj,integral_add_right_eq_self (fun x => F x^2),
    integral_const_mul,corr_self_zero, corr]
  ring

end DeGregorio.Ray

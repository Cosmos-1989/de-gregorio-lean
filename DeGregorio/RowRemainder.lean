module
public import DeGregorio.RayCoordinates
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The finite part of a row with a physical diagonal cutoff

The two square roots have cancelling first variations when the radius
exceeds the cutoff. For smaller radii the bound by a constant suffices.
-/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Ray

def remainder (r a : ℝ) := √(r*(r-a))/a + √(r*(r+a))/a - 2*r/a

theorem root_deviation {r a y : ℝ} (hr : 0 < r) (ha : 0 < a)
    (hy : y ∈ Icc (r-a) (r+a)) :
    |√(r*y) - r| ≤ a := by
  rw [abs_le]
  constructor
  · by_cases hh : a ≤ r
    · have he : r-a ≤ √(r*y) := Real.le_sqrt_of_sq_le
        (by nlinarith [mul_le_mul_of_nonneg_left hy.1 hr.le,
          mul_nonneg ha.le (sub_nonneg.mpr hh)])
      linarith
    linarith [Real.sqrt_nonneg (r*y)]
  have he : √(r*y) ≤ r+a := Real.sqrt_le_iff.mpr ⟨by positivity,
    by nlinarith [mul_le_mul_of_nonneg_left hy.2 hr.le]⟩
  linarith

theorem remainder_le {r a : ℝ} (hr : 0 < r) (ha : 0 < a) :
    |remainder r a| ≤ 2 * min 1 (a/r) := by
  have hh : r-a ≤ r+a := by linarith
  have hm := root_deviation hr ha (left_mem_Icc.mpr hh)
  have hp := root_deviation hr ha (right_mem_Icc.mpr hh)
  let A := √(r*(r-a))
  let B := √(r*(r+a))
  have he : remainder r a = ((A-r)+(B-r))/a := by unfold remainder A B; ring
  rw [he, abs_div, abs_of_pos ha]
  by_cases h : a ≤ r
  · have ha' : A^2 = r*(r-a) := Real.sq_sqrt (mul_nonneg hr.le (sub_nonneg.mpr h))
    have hb' : B^2 = r*(r+a) := Real.sq_sqrt (by positivity)
    have hs : (A-r)^2 ≤ a^2 := sq_le_sq.mpr (hm.trans (le_abs_self a))
    have ht : (B-r)^2 ≤ a^2 := sq_le_sq.mpr (hp.trans (le_abs_self a))
    have hn : (A-r)+(B-r) ≤ 0 := by
      apply nonpos_of_mul_nonpos_right _ hr
      nlinarith only [ha',hb',sq_nonneg (A-r),sq_nonneg (B-r)]
    rw [min_eq_right ((div_le_one hr).mpr h),abs_of_nonpos hn,div_le_iff₀ ha,
      ← mul_div_assoc,div_mul_eq_mul_div,le_div_iff₀ hr]
    nlinarith only [ha',hb',hs,ht,sq_nonneg a]
  rw [min_eq_left ((one_le_div hr).mpr (le_of_not_ge h)),mul_one,div_le_iff₀ ha,two_mul]
  exact (abs_add_le _ _).trans (add_le_add hm hp)

theorem remainder_limit {r : ℝ} (hr : 0 < r) :
    Tendsto (remainder r) (𝓝[>] 0) (𝓝 0) := by
  have hc : Continuous (fun a : ℝ => 2 * (a/r)) := by fun_prop
  have hl : Tendsto (fun a : ℝ => 2 * (a/r)) (𝓝[>] 0) (𝓝 0) := by
    simpa using hc.continuousWithinAt (x := 0) (s := Ioi 0) |>.tendsto
  apply squeeze_zero_norm' _ hl
  filter_upwards [eventually_mem_nhdsWithin] with a ha
  rw [norm_eq_abs]
  exact (remainder_le hr ha).trans
    (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num))

theorem remainder_integral {G : ℝ → ℝ} (hg : Integrable G) :
    Tendsto (fun a => ∫ t, remainder (exp t) a * G t) (𝓝[>] 0) (𝓝 0) := by
  have hm (a : ℝ) : Continuous (fun t => remainder (exp t) a) := by
    unfold remainder
    fun_prop
  have he := tendsto_integral_filter_of_dominated_convergence
    (F := fun a t => remainder (exp t) a * G t) (f := fun _ => (0 : ℝ))
    (l := 𝓝[>] (0 : ℝ)) (fun t => 2*‖G t‖)
    (Eventually.of_forall fun a => (hm a).aestronglyMeasurable.mul hg.aestronglyMeasurable)
    (show ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ᵐ t, ‖remainder (exp t) a * G t‖ ≤ 2*‖G t‖ by
      filter_upwards [eventually_mem_nhdsWithin] with a ha
      refine Eventually.of_forall (fun t => ?_)
      rw [norm_mul,norm_eq_abs (remainder _ _)]
      exact mul_le_mul_of_nonneg_right ((remainder_le (exp_pos t) ha).trans
        (mul_le_of_le_one_right (by norm_num) (min_le_left _ _))) (norm_nonneg _))
    (hg.norm.const_mul 2) (Eventually.of_forall (fun t => by
      simpa using (remainder_limit (exp_pos t)).mul_const (G t)))
  simpa using he

end DeGregorio.Ray

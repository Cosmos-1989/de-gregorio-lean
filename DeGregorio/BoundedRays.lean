module
public import DeGregorio.RayClasses
public import DeGregorio.BoundaryFlux

/-!
# Bounded densities without an outer cutoff

A periodic density need not have a bounded primitive. In logarithmic
coordinates both the value and the primitive decay at least as
exp(-t/2) at the right end. The transformed value can oscillate
rapidly there. Interpolation gives a uniform square-root modulus.
-/

@[expose] public section
noncomputable section
open Real Set MeasureTheory
open scoped ENNReal
namespace DeGregorio.Ray

variable {n : ℝ → ℝ} {P : ℝ}

theorem bounded_profile (hn : Continuous n) (hb : ∀ x, |n x| ≤ P)
    (hz : ∀ x, 0 ≤ x → |n x| ≤ P*x) : Admissible (3/2) n := by
  apply admissible_of_bounds (a := 0) (M := P) hn (by norm_num : (-1/2:ℝ) < 0)
  · intro t _
    have hm := (abs_nonneg _).trans (hb 0)
    have he (x : ℝ) (hx : x ∈ Icc 0 (exp t)) : |n x| ≤ P * exp t :=
      (hz x hx.1).trans (mul_le_mul_of_nonneg_left hx.2 hm)
    have hi := profile_bound (α := 3/2) he
    rwa [mul_assoc,← exp_add,show t+(1-3/2)*t = (1/2)*t by ring] at hi
  intro t _
  simpa only [show (1:ℝ)-3/2 = -1/2 by norm_num] using
    profile_bound (α := 3/2) (n := n) (t := t) (fun x _ => hb x)

theorem linear_ray (h : Flux.Test n P) (hz : n 0 = 0) (x : ℝ) (hx : 0 ≤ x) : |n x| ≤ P*x := by
  simpa only [hz,sub_zero,abs_of_nonneg hx] using h.lip x 0

theorem bounded_admissible (h : Flux.Test n P) (hz : n 0 = 0) :
    Admissible (3/2) n :=
  bounded_profile h.cont h.bound (linear_ray h hz)

theorem bounded_size (h : Flux.Test n P) (hz : n 0 = 0) (t : ℝ) :
    |transformed (3/2) n t| ≤ P := by
  rw [transformed,abs_mul,abs_of_pos (exp_pos _)]
  rcases le_total 0 t with ht|ht
  · exact (mul_le_of_le_one_left (abs_nonneg _) (exp_le_one_iff.mpr (by linarith))).trans
      (h.bound _)
  refine (mul_le_mul_of_nonneg_left (linear_ray h hz _ (exp_pos t).le) (exp_pos _).le).trans ?_
  rw [mul_left_comm,← exp_add]
  exact mul_le_of_le_one_right h.nonneg (exp_le_one_iff.mpr (by linarith))

theorem short_change (h : Flux.Test n P) (t : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    |n (exp (t+s)) - n (exp t)|^2 ≤ (2*P)^2 * s * exp (t+s) := by
  have hm := h.nonneg
  have he : |exp (t+s) - exp t| ≤ s * exp (t+s) := by
    rw [abs_of_nonneg (sub_nonneg.mpr (exp_le_exp.mpr (by linarith)))]
    have hb := mul_le_mul_of_nonneg_left (add_one_le_exp (-s)) (exp_pos (t+s)).le
    rw [← exp_add,add_neg_cancel_right] at hb
    linarith
  have hi := (h.lip _ _).trans (mul_le_mul_of_nonneg_left he hm)
  have hj := (abs_sub (n (exp (t+s))) (n (exp t))).trans (add_le_add (h.bound _) (h.bound _))
  rw [sq]
  refine (mul_le_mul hj hi (abs_nonneg _) (by positivity)).trans ?_
  nlinarith only [show 0 ≤ P^2*s*exp (t+s) by positivity]

theorem scaled_change (h : Flux.Test n P) (t : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    exp ((1-3/2)*(t+s)) * |n (exp (t+s)) - n (exp t)| ≤ 2*P*√s := by
  have hm := h.nonneg
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,Real.sq_sqrt hs,← exp_natCast_mul,
    show (↑(2:ℕ):ℝ) * ((1-3/2)*(t+s)) = -(t+s) by norm_num; ring,exp_neg,
    inv_mul_eq_div,div_le_iff₀ (exp_pos _)]
  exact short_change h t hs

theorem transform_modulus (h : Flux.Test n P) (hz : n 0 = 0) (t : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    |transformed (3/2) n (t+s) - transformed (3/2) n t| ≤ 2*P*√s + P*s := by
  have he : transformed (3/2) n (t+s) - transformed (3/2) n t =
      exp ((1-3/2)*(t+s)) * (n (exp (t+s)) - n (exp t)) +
      transformed (3/2) n t * (exp ((1-3/2)*s) - 1) := by
    simp only [transformed,mul_add,exp_add]
    ring
  rw [he]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul,abs_of_pos (exp_pos _)]
    exact scaled_change h t hs
  rw [abs_mul,abs_of_nonpos (sub_nonpos.mpr (exp_le_one_iff.mpr (by linarith)))]
  refine mul_le_mul (bounded_size h hz t) ?_
    (neg_nonneg.mpr (sub_nonpos.mpr (exp_le_one_iff.mpr (by linarith)))) h.nonneg
  linarith only [hs,add_one_le_exp ((1-3/2)*s)]

theorem transform_change (h : Flux.Test n P) (hz : n 0 = 0) (t s : ℝ) :
    |transformed (3/2) n (t+s) - transformed (3/2) n t| ≤ 2*P*√|s| + P*|s| := by
  rcases le_total 0 s with hs|hs
  · rw [abs_of_nonneg hs]
    exact transform_modulus h hz t hs
  rw [abs_of_nonpos hs,abs_sub_comm]
  simpa only [add_neg_cancel_right] using transform_modulus h hz (t+s) (neg_nonneg.mpr hs)

end DeGregorio.Ray

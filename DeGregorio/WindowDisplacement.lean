module
public import DeGregorio.PeriodicTransform
public import DeGregorio.WindowBand

/-!
# Moving the center of a large window

All sources must be integrated over the same interval when forming
a bracket. Moving its center costs only the two short end intervals.
-/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio
open Line

namespace Flux.Test
variable {f : ℝ → ℝ} {P : ℝ} (h : Test f P)
include h

theorem window_far {t u v a b : ℝ} (hb : 0 < b) (hu : u ≤ v)
    (hh : ∀ z ∈ Icc u v, b/2 ≤ |t-z|) :
    |window f u v a t| ≤ 2*P/b * (v-u) := by
  rw [window,← norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 2*P/b)
    (fun z hz => ?_)).trans_eq (by rw [abs_of_nonneg (sub_nonneg.mpr hu)])
  rw [uIoc_of_le hu] at hz
  have hx := hh z (Ioc_subset_Icc_self hz)
  have hp : 0 ≤ P := h.nonneg
  rw [norm_eq_abs,abs_mul,pole]
  split
  · rw [abs_inv]
    refine (mul_le_mul (h.bound _) (inv_anti₀ (half_pos hb) hx)
      (by positivity) hp).trans_eq ?_
    ring
  rw [abs_zero,mul_zero]
  positivity

theorem window_displacement {a b t y r : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hbr : 2*r ≤ b) (ht : t ∈ Icc (y-r) y) :
    |window f (y-b) (y+b) a t - window f (t-b) (t+b) a t| ≤ 2*(2*P/b*r) := by
  have hp : 0 ≤ 2*P/b := div_nonneg (mul_nonneg two_pos.le h.nonneg) hb.le
  have hi : |window f (t-b) (y-b) a t| ≤ 2*P/b*r := by
    apply (h.window_far hb (show t-b ≤ y-b by linarith [ht.2]) ?_).trans
    · exact mul_le_mul_of_nonneg_left (by linarith [ht.1]) hp
    intro z hz
    exact (show b/2 ≤ t-z by linarith [ht.1,hz.2]).trans (le_abs_self _)
  have hj : |window f (t+b) (y+b) a t| ≤ 2*P/b*r := by
    apply (h.window_far hb (add_le_add_left ht.2 b) ?_).trans
    · exact mul_le_mul_of_nonneg_left (by linarith [ht.1]) hp
    intro z hz
    exact (show b/2 ≤ -(t-z) by linarith [hz.1]).trans (neg_le_abs _)
  have hv (l m u : ℝ) : window f l m a t + window f m u a t = window f l u a t :=
    intervalIntegral.integral_add_adjacent_intervals (window_int h.cont ha t) (window_int h.cont ha t)
  have he : window f (y-b) (y+b) a t - window f (t-b) (t+b) a t =
      window f (t+b) (y+b) a t - window f (t-b) (y-b) a t := by
    linarith only [hv (t-b) (y-b) (y+b),hv (t-b) (t+b) (y+b)]
  rw [he,two_mul]
  exact (abs_sub _ _).trans (add_le_add hj hi)

theorem window_error {a b t y r : ℝ} (ha : 0 < a) (hb : a ≤ b)
    (hbr : 2*r ≤ b) (ht : t ∈ Icc (y-r) y) :
    |window f (y-b) (y+b) a t - (transform f t - band f a t)| ≤
      (4*P*r+tailCost P)/b := by
  have hi := h.window_displacement ha (ha.trans_le hb) hbr ht
  rw [h.regular.window_band ha hb] at hi
  have hj := h.approximation t (ha.trans_le hb)
  rw [abs_sub_comm] at hj
  have hs := (abs_add_le _ _).trans (add_le_add hi hj)
  convert hs using 1
  · congr 1
    ring
  ring

end Flux.Test
end DeGregorio
